"""Reviewable source proof evidence. Reference links are clues, not equivalence proofs."""

import hashlib
import json
from pathlib import Path
import re

from .execution import digest, require
from .extraction import discovered_calls
from .manifest import proof_names, string


# Follow constants in the statement through local definitions. A call mentioned
# only by a tactic or an auxiliary proof is not evidence about the statement.
def reference_commands(names, module):
    return """
open Lean in
run_cmd do
  let env ← getEnv
  for n in [NAMES] do
    let some (.thmInfo th) := env.find? n | throwError "expected theorem"
    let ty ← Lean.Elab.Command.liftTermElabM do
      return (← Lean.Meta.ppExpr th.type).pretty
    let mut pending := [n]
    let mut seen : Lean.NameSet := {}
    let mut refs : Lean.NameSet := {}
    while let k :: ks := pending do
      pending := ks
      if seen.contains k then continue
      seen := seen.insert k
      let some decl := env.find? k | continue
      let body := match decl with
        | .defnInfo d => d.value.getUsedConstants
        | _ => #[]
      for r in decl.type.getUsedConstants ++ body do
        if env.constants.map₂.contains r then
          pending := r :: pending
        else if let some idx := env.getModuleIdxFor? r then
          let mod := env.header.moduleNames[idx.toNat]!
          if (`MODULE).isPrefixOf mod then refs := refs.insert r
    let row := Json.mkObj [("name", toJson n.toString), ("type", toJson ty),
      ("helpers", toJson ((seen.erase n).toList.map Name.toString)),
      ("references", toJson (refs.toList.map Name.toString))]
    logInfo m!"SRBL_PROVENANCE {row.compress}"
""".replace("MODULE", module).replace("[NAMES]", "[" + ", ".join("`" + n for n in names) + "]")


def read_references(log, names):
    rows = {}
    for line in log.read_text().splitlines():
        match = re.match(r"^(?:.*: info: )?SRBL_PROVENANCE (\{.*\})$", line)
        if match:
            row = json.loads(match[1])
            name = row.pop("name")
            require(name not in rows, f"duplicate provenance for {name}")
            rows[name] = row
    require(rows.keys() == set(names), "missing or unexpected Lean theorem provenance")
    return rows


def model_inputs(log):
    """Fingerprint imported Soroban sources, independent of the checkout path."""
    for line in reversed(log.read_text().splitlines()):
        if line.startswith("{") and '"importArts"' in line:
            imports = json.loads(line)["importArts"]
            result = {}
            for name, files in imports.items():
                if name.split(".")[0] not in ("SorobanLean", "SorobanLeanAeneas"):
                    continue
                root, sep, rel = files[0][0].rpartition("/.lake/build/lib/lean/")
                source = Path(root) / Path(rel).with_suffix(".lean")
                result[name] = digest(source) if sep and source.is_file() else None
            return result
    return {}


def fingerprint(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True).encode()).hexdigest()


def resolved(value):
    return string(value) and value.strip().casefold() not in {"open", "pending", "todo", "tbd", "unknown", "unresolved"}


def review_issues(draft, review, theorems):
    """Return all changed inputs and unresolved decisions in one pass."""
    require(isinstance(review, dict) and review.keys() == draft.keys()
            and review["format"] == draft["format"], "expected the srbl-review-v1 object")
    for key in ("inputs", "properties", "obligations"):
        require(isinstance(review[key], dict), f"review requires a {key} object")
    before, after = review["inputs"], draft["inputs"]
    changed = sorted(k for k in before.keys() | after.keys() if k not in before or k not in after or before[k] != after[k])
    missing = [] if resolved(review["reviewer"]) else ["reviewer"]
    for key in ("properties", "obligations"):
        if review[key].keys() != draft[key].keys():
            missing.append(f"{key} set changed")
    for key in draft["obligations"]:
        if not resolved(review["obligations"].get(key)):
            missing.append(key)
    for name in draft["properties"]:
        prop = review["properties"].get(name)
        if not isinstance(prop, dict) or not resolved(prop.get("correspondence")):
            missing.append(f"{name}: correspondence")
        witness = prop.get("witness") if isinstance(prop, dict) else None
        if not (isinstance(witness, dict) and len(witness) == 1 and
                (resolved(witness.get("not_required")) or
                 (string(witness.get("theorem")) and witness["theorem"] in theorems))):
            missing.append(f"{name}: checked witness or reason it is unnecessary")
    return changed, missing


def emit_evidence(output, root, manifest, report, names, review_path):
    statements = read_references(output / "lean-proof.log", names)
    models = model_inputs(output / "lean-imports.log")
    functions = json.loads((output / "rust-inventory.json").read_text())
    inputs = {"manifest": report["manifest_sha256"], "proof": report["proof_sha256"],
              "wasm": report["wasm_sha256"], "assumptions": fingerprint(report["assumptions"]),
              "statement_types": fingerprint(report.get("theorem_type_sha256")),
              "tools": fingerprint(report["tools"]), "models": fingerprint(models)}
    for name, sha in report["lean_inputs_sha256"].items():
        group = "binding" if name.endswith("External.lean") else "lean"
        inputs[f"{group}/{name}"] = sha
    for kind in ("audit", "contract"):
        cargo = root / manifest[kind]
        inputs[kind] = digest(cargo)
        lock = next((p / "Cargo.lock" for p in cargo.parents
                     if p.is_relative_to(root) and (p / "Cargo.lock").is_file()), None)
        if lock:
            inputs[f"{kind}/Cargo.lock"] = digest(lock)

    for file in {f["file"] for f in functions if f.get("file")}:
        path = ((root / manifest["audit"]).parent / file).resolve()
        if path.suffix != ".rs" or not path.is_file():
            continue
        if path.is_relative_to(root):
            inputs[f"rust/{path.relative_to(root)}"] = digest(path)
        elif "/aeneas-bridge/rust/" in path.as_posix():
            inputs["shim/" + path.as_posix().split("/aeneas-bridge/rust/")[-1]] = digest(path)

    gaps = {f"{ep}: unmapped endpoint": "" for ep in report["unmapped_endpoints"]}
    for prop, coverage in report["invariants"].items():
        for ep in coverage["unclassified_endpoints"]:
            gaps[f"{prop}: no preservation theorem for {ep}"] = ""
    if not models or not all(models.values()):
        gaps["imported model sources unavailable"] = ""
    endpoints = {}
    for endpoint, graph in discovered_calls(report["endpoints"], functions).items():
        calls = graph["reachable_static_functions"]
        ids = {c["id"] for c in graph["source_candidates"]}
        roots = [f for f in calls if f["id"] in ids]
        opaque = [f["path"] for f in calls if not f["body_available"]]
        endpoints[endpoint] = {
            "roots": [{k: f[k] for k in ("path", "file", "line", "lean_candidates")} for f in roots],
            "reachable": sorted({symbol for f in calls for symbol in f["lean_candidates"]}),
            "opaque": opaque, "unresolved": graph["unresolved_calls"], "missing": graph["missing_function_ids"],
        }
        if len(roots) != 1 or len(roots[0]["lean_candidates"]) != 1:
            gaps[f"{endpoint}: missing or ambiguous root"] = ""
        if opaque or graph["unresolved_calls"] or graph["missing_function_ids"]:
            gaps[f"{endpoint}: opaque or unresolved calls"] = ""
    properties = {}
    for prop in manifest["properties"]:
        links = {}
        for endpoint in prop["endpoints"]:
            applicable = ([prop["preservation"][endpoint]] if prop["kind"] == "invariant" else proof_names(prop))
            refs = {r for name in applicable for r in statements[name]["references"]}
            links[endpoint] = sorted(refs.intersection(endpoints[endpoint]["reachable"]))
            if not links[endpoint]:
                gaps[f"{prop['id']}: no statement reference for {endpoint}"] = ""
        properties[prop["id"]] = {**prop, "links": links}

    inputs["links"] = fingerprint([endpoints, {key: p["links"] for key, p in properties.items()}])
    review = {"format": "srbl-review-v1", "inputs": inputs, "reviewer": "",
              "properties": {k: {"correspondence": "", "witness": None} for k in properties},
              "obligations": gaps}
    evidence = {"format": "srbl-evidence-v1", "scope": "source proof with modeled dependencies",
                "source": report["source"], "package": manifest.get("package"), "audit": manifest["audit"],
                "tools": report["tools"], "models": models, "assumptions": report["assumptions"],
                "contract": manifest["contract"], "wasm_sha256": report["wasm_sha256"],
                "statement_lock": report.get("theorem_type_sha256"), "wasm_test": manifest["wasm_test"],
                "endpoints": endpoints, "properties": properties, "theorems": statements,
                "review": review, "status": "review_required"}
    path = output / "evidence.json"
    changed, unresolved = [], []
    if review_path is not None:
        require(review_path.resolve() != path.resolve(), "use a separate reviewed input file")
        reviewed = json.loads(review_path.read_text())
        changed, unresolved = review_issues(review, reviewed, statements)
        evidence.update(changed=changed, unresolved=unresolved, status="review_rejected")
        if not changed and not unresolved:
            evidence.update(review=reviewed, status="reviewed")
    path.write_text(json.dumps(evidence, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    require(not changed and not unresolved, f"review rejected: {', '.join(changed + unresolved)}. See {path}")
