"""Independently refute elaborated Lusterna claims in completed local audit outputs."""
import argparse
from pathlib import Path
import json
import os
import re
import shutil
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from benchmarks.qualification import audit_external as audit, prepare
from srbl_core.execution import CheckError, digest, require
from srbl_core.goals import unique_object


PRELUDE = """
open Aeneas Aeneas.Std Result Lusterna.Spec
open Lean Elab Term

-- Obtain only the elaborated type. The original, unfinished proof is never applied.
elab "statement_of " n:ident tag:num title:str root:ident : term => do
  let .thmInfo info ← getConstInfo n.getId | throwError "expected theorem"
  unless info.levelParams.isEmpty do throwError "expected closed statement"
  unless lusternaAttr.getParam? (← getEnv) n.getId == some (tag.getNat, title.getString) do
    throwError "different property label"
  unless info.type.getUsedConstants.contains root.getId do throwError "missing target"
  return info.type

-- Even with this total projection, the proof below must establish a successful
-- return. The fallback can never witness an error or divergence as a value.
private def returnedU32 (r : Result Std.U32) : Std.U32 :=
  match Result.match r with
  | .ok value => value
  | _ => 0#u32

private def sampleEnv : soroban_sdk.env.Env := by
  first | exact ⟨⟩ | exact ⟨()⟩ | exact () | exact default
        | exact ⟨default⟩ | exact ⟨⟨⟩⟩ | exact ⟨⟨⟨⟩⟩⟩
"""


def tagged_claims(folder, project, report):
    """Use the local log for names only. Recheck labels and targets in Lean."""
    cases = {c["id"]: c for c in project["cases"]}
    require(report["cases"].keys() == cases.keys(), "different report cases")
    requested = {key for key, row in report["cases"].items() if row["verdict"] == "Refuted"}
    tags = {}
    for line in (folder / "audit.log").read_text().splitlines():
        if not line.startswith("{"):
            continue
        tag = json.loads(line, object_pairs_hook=unique_object)
        key = tag["title"]
        if key not in requested or "sorryAx" not in tag["axioms"]:
            continue
        case = cases[key]
        root = ".".join([case["package"].replace("-", "_"), project["struct"], case["endpoint"]])
        require(tag["function"] == root and tag["id"] == case["lusterna_id"] and
                tag["issues"] == [] and tag["dropsWrites"] is False, f"incompatible theorem for {key}")
        require(key not in tags and audit.LEAN_NAME.fullmatch(tag["module"]) and
                audit.LEAN_NAME.fullmatch(tag["name"]), f"ambiguous or unsupported theorem for {key}")
        tags[key] = dict(original=tag["name"], module=tag["module"], root=root, inputs=case["sample"],
                         number=tag["id"], theorem=f"negated_{tag['id']}")
    require(requested == tags.keys(), f"missing unfinished theorem for {sorted(requested - tags.keys())}")
    return tags


def proof(key, entry):
    x, y = entry["inputs"]
    require(all(type(v) is int and 0 <= v < 2**32 for v in (x, y)), "invalid u32 witness")
    root, name = entry["root"], entry["theorem"]
    args = f"sampleEnv (⟨{x}#32⟩ : Std.U32) (⟨{y}#32⟩ : Std.U32)"
    # One nested computation starts with checked addition. Kernel-check the
    # intermediate value too, then eliminate its bind using Aeneas's lemma.
    low = unfold = simplify = ""
    if x + y < 2**32:
        low = f"  have low : (⟨{x}#32⟩ : Std.U32) + (⟨{y}#32⟩ : Std.U32) = ok (⟨{x + y}#32⟩ : Std.U32) := by rfl\n"
        unfold = f" | (unfold {root}; simp only [low, bind_ok]; rfl)"
        simplify = f"  try (unfold {root} at observed; simp only [low, bind_ok] at observed)\n"
    return f"""
theorem {name} : ¬ (statement_of {entry['original']} {entry['number']} "{key}" {root}) := by
  intro valid
  have observed := valid {args}
  try rw [U32.max_eq] at observed
{low}  have computed : {root} {args} = ok (returnedU32 ({root} {args})) := by
    first | rfl{unfold}
  rw [computed] at observed
  first | rw [WP.spec_ok] at observed | rw [fspec_ok] at observed | rw [WP.dspec_ok] at observed
{simplify}  revert observed
  decide +kernel

#print {name}
#print axioms {name}
"""


def rebuild(folder, out, report, tags):
    files = {Path(path).relative_to("lusterna/lean"): pin for path, pin in report["inputs"].items()
             if path.startswith("lusterna/lean/")}
    require(all(Path(path) in files for path in audit.CONFIG), "incomplete Lake configuration")
    for rel, pin in files.items():
        require(".." not in rel.parts and (str(rel) in audit.CONFIG or (
            rel.parts[0] in ("Extraction", "Spec") and rel.suffix == ".lean")), "unexpected audit input")
        target = out / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(folder / rel, target)
        require(digest(target) == pin, f"changed Lean file {rel}")
    imports = sorted({f"import {entry['module']}" for entry in tags.values()})
    program = "\n".join(imports) + "\n" + PRELUDE + "".join(proof(k, v) for k, v in tags.items())
    file = out / "Negations.lean"
    file.write_text(program)
    env = dict(os.environ, GIT_ALLOW_PROTOCOL="file", CARGO_NET_OFFLINE="true", MATHLIB_NO_CACHE_ON_UPDATE="1")
    env.setdefault("LEAN_NUM_THREADS", "2")
    for log, args, timeout in [("build.log", ["lake", "build", "Spec"], 900),
                               ("proof.log", ["lake", "env", "lean", file.name], 240)]:
        with (out / log).open("x") as stream:
            subprocess.run(args, cwd=out, env=env, stdout=stream, stderr=subprocess.STDOUT,
                           timeout=timeout, check=True)
    require(file.read_text() == program and all(digest(out / path) == pin for path, pin in files.items()),
            "generated inputs changed during rebuild")
    axioms = audit.check_dependencies((out / "proof.log").read_text(), {v["theorem"] for v in tags.values()})
    for entry in tags.values():
        entry["axioms"] = axioms[entry["theorem"]]
    return digest(file)


def run(directory, out):
    directory, out = directory.resolve(strict=True), out.resolve()
    require(not out.is_relative_to(directory), "use a fresh directory outside the audit")
    summary = audit.read(directory / "summary.json")
    projects = {p["id"]: p for p in prepare.manifest()["projects"] if p["scope"] == "matched"}
    require(summary["format"] == "srbl-external-audit-v1" and summary["reports"] and
            summary["manifest_sha256"] == digest(prepare.FIXTURES / "manifest.json"),
            "unexpected external audit or manifest")
    out.mkdir(parents=True)
    result = dict(format="srbl-external-negations-v1", source_sha256=digest(directory / "summary.json"),
                  refuted=summary["reported"].get("Refuted", 0), checked=0, invalid=0, reports={})
    for rel, pin in summary["reports"].items():
        require(re.fullmatch(r"[123]/[a-z0-9-]+", rel) and Path(rel).name in projects, "unknown trial")
        trial, project = rel.split("/")
        folder, dest = directory / rel, out / rel
        dest.mkdir(parents=True)
        item = dict(audit_sha256=pin, status="invalid", cases={})
        try:
            path = folder / "audit.json"
            require(digest(path) == pin, "changed external audit")
            report = audit.read(path)
            require(report["trial"] == int(trial) and report["project"] == project and
                    report["status"] == "checked", "incomplete or mismatched trial")
            tags = tagged_claims(folder, projects[project], report)
            if tags:
                item["proof_sha256"] = rebuild(folder, dest, report, tags)
            item.update(status="checked", cases=tags)
            result["checked"] += len(tags)
        except (CheckError, OSError, KeyError, TypeError, ValueError, AttributeError,
                subprocess.SubprocessError) as error:
            item["diagnostic"] = str(error)
            result["invalid"] += 1
        prepare.write_json(dest / "negations.json", item)
        result["reports"][rel] = digest(dest / "negations.json")
        print(f"{rel} {item.get('diagnostic', item['status'])}", flush=True)
    prepare.write_json(out / "summary.json", result)
    print(f"Checked {result['checked']} of {result['refuted']} reported refutations")
    return int(result["invalid"] > 0 or result["checked"] != result["refuted"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    sys.exit(run(args.audit, args.out))
