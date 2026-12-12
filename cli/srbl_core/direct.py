"""Explicit contracts for arbitrary Lean propositions over generated entry points."""

import json
import re

from .execution import digest, lean_inputs, require
from .goals import unique_object
from .lean import reviewed_statements
from .manifest import IDENT, proof_names, shape, string


FORMAT = "srbl-formal-spec-v1"
LIMIT = ("Only the supplied Lean propositions are checked. Correspondence with prose, "
         "non-vacuity and completeness of the intended behavior are assumed.")


def specification(manifest, goals_path, signatures, roots):
    """Build the authoring input from a trusted root mapping. Never derives a verdict."""
    properties = {}
    for prop in manifest["properties"]:
        fields = ("theorem",) if prop["kind"] == "rule" else ("initialization", "preservation")
        properties[prop["id"]] = {**{k: prop[k] for k in fields},
                                  "roots": {ep: roots[ep] for ep in prop["endpoints"]}}
    return dict(format=FORMAT, goals_sha256=digest(goals_path), signatures_sha256=digest(signatures),
                properties=properties)


def load_spec(path, out):
    raw = path.read_bytes()
    spec = json.loads(raw, object_pairs_hook=unique_object)
    shape(spec, ("format", "goals_sha256", "signatures_sha256", "properties"), "formal specification")
    require(spec["format"] == FORMAT, "unsupported formal specification version")
    for key in ("goals_sha256", "signatures_sha256"):
        require(string(spec[key]) and re.fullmatch("[0-9a-f]{64}", spec[key]), f"invalid {key}")
    require(isinstance(spec["properties"], dict) and spec["properties"], "expected formal properties")
    (out / "formal-spec.json").write_bytes(raw)
    return spec


def validate(spec, manifest, goals, goals_path, signatures):
    """Check all user-selected associations before running the build."""
    props = {p["id"]: p for p in manifest["properties"]}
    require(props.keys() == {g["id"] for g in goals["goals"]}, "formal goals must cover every property")
    for goal in goals["goals"]:
        prop = props[goal["id"]]
        require("extracted_source" in goal["requires"], "formal goals must request extracted_source")
        require(all(goal[k] == prop[k] for k in ("kind", "endpoints", "statement")),
                f"{goal['id']}: goal differs from manifest")
    names = [name for prop in props.values() for name in proof_names(prop)]
    require(len(names) == len(set(names)), "use a distinct theorem for each formal obligation")
    roots = {}
    if spec["properties"].keys() != props.keys():
        return False
    for key, prop in props.items():
        row = spec["properties"][key]
        require(isinstance(row, dict) and isinstance(row.get("roots"), dict), f"{key}: expected roots")
        if row["roots"].keys() != set(prop["endpoints"]):
            return False
        for ep, name in row["roots"].items():
            require(string(name) and IDENT.fullmatch(name), f"{ep}: invalid generated name")
            roots[ep] = name
    return spec == specification(manifest, goals_path, signatures, roots)


def audited_signatures(spec, manifest, signatures, out):
    """Append Lean checks to the independent definitions before hashing their exact values."""
    source = signatures.read_text()
    for row in spec["properties"].values():
        for name in proof_names(row):
            required = [root for ep, root in row["roots"].items()
                        if row.get("theorem") == name or row.get("preservation", {}).get(ep) == name]
            roots = ", ".join("`" + r for r in required)
            source += f"""
open Lean in
run_cmd do
  let env ← getEnv
  let some (.defnInfo decl) := env.constants.map₂.find? `{name}
    | throwError "expected local signature {name}"
  let refs := decl.value.getUsedConstants
  for ref in refs do
    if env.constants.map₂.contains ref then
      throwError "signature {name} depends on a local declaration"
  for root in ([{roots}] : List Name) do
    unless refs.contains root do
      throwError "{name} must directly reference {{root}}"
    let some idx := env.getModuleIdxFor? root | throwError "missing imported root {{root}}"
    unless env.header.moduleNames[idx.toNat]! == `{manifest["module"]}.Funs do
      throwError "{{root}} must come from the generated implementation"
"""
    path = out / "FormalSignatures.lean"
    path.write_text(source)
    return path


def unchanged(args, root, manifest, spec, goals_path, signatures, report, provenance, out):
    """Recheck the selected sources after proof and independent signature elaboration."""
    return (digest(args.formal_spec) == digest(out / "formal-spec.json")
            and digest(goals_path) == spec["goals_sha256"]
            and digest(signatures) == spec["signatures_sha256"]
            and digest(args.manifest) == report["manifest_sha256"]
            and digest(root / manifest["proof"]) == report["proof_sha256"]
            and reviewed_statements(root, manifest) == report["theorem_type_sha256"]
            and lean_inputs(root / manifest["lean"]) == report["lean_inputs_sha256"]
            and all(digest(root / path) == sha for pkg in provenance["packages"].values()
                    for path, sha in pkg["sources"].items()))


def obligations(row, provenance, theorems):
    # A local declaration could share a name with an imported constant from
    # the independent signature yet have a different definition.
    missing = [f"{name}: statement depends on local declarations"
               for name in proof_names(row) if theorems[name]["helpers"]]
    for ep, root in row["roots"].items():
        entry = provenance["endpoints"][ep]
        if entry["kind"] != "original" or not entry["abi"] or entry["abi"]["name"] != ep:
            missing.append(f"{ep}: expected original ABI entry")
        if entry["root"] != root:
            missing.append(f"{ep}: generated root mismatch")
    return missing
