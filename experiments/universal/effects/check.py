"""Recompile the evaluator and inspect the actual Lean theorem dependency graph."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
from schedule.check import require, sha, statements

MODULES = ("Writes", "External", "Retain", "Typed", "Guest", "Diagnostic", "BoundGuest", "TypedDependencies")
DEPS = ("shadow", "debuggate", "eventpush", "metererror", "trampoline", "evaluation", "correspondence", "dataflow", "delivery", "tracecells", "lifecycle",
        "hook", "escalation", "representation")
ROOT_CLAIM = "SorobanUniversal.Sequence.Writes.guest_checked"


def dependencies(log):
    return {line.split()[1] for line in log.splitlines() if line.startswith("SRBL_DEPENDENCY ")}


def check(bundle, out):
    pins = json.loads((HERE / "pins.json").read_text())
    for dep in DEPS:
        parent = json.loads((bundle / dep / "report.json").read_text())
        frozen = (HERE.parent / dep / "pins.json").read_bytes()
        require(parent["pins"] == json.loads(frozen) and sha(frozen) == pins["imports"][dep] and
                parent["production_import_equivalence"] == "open", "stale " + dep)
    code = {m: (HERE / (m + ".lean")).read_bytes() for m in MODULES}
    require({k: sha(v) for k, v in code.items()} == pins["modules"], "evaluator drift")
    audit = HERE.parent / "replay/Audit.lean"
    require(sha(audit.read_bytes()) == pins["audit"], "audit drift")
    out.mkdir(parents=True)
    env = dict(os.environ, LEAN_NUM_THREADS="2", CARGO_NET_OFFLINE="true",
               LEAN_PATH=os.pathsep.join(map(str, [out, *(bundle / k for k in DEPS)])))
    env.pop("LEAN_SRC_PATH", None)

    def build(name, contents, status=0):
        src = out / (name + ".lean")
        src.write_bytes(contents)
        log = out / (name + ".log")
        with log.open("w") as stream:
            run = subprocess.run(["lake", "env", "lean", "--root=" + str(out), "-o",
                                  out / (name + ".olean"), src], env=env, cwd=ROOT / "aeneas-bridge",
                                 stdout=stream, stderr=subprocess.STDOUT, timeout=600)
        require(run.returncode == status, "unexpected status in " + str(log))
        return log.read_text()

    build("Audit", audit.read_bytes())
    logs = {k: build(k, v) for k, v in code.items()}
    require(statements("\n".join(logs.values())) == pins["statements"], "evaluator statement drift")
    used = dependencies(logs["TypedDependencies"])
    require(ROOT_CLAIM in used and set(pins["required"]) <= used, "missing proof dependency")
    changed = code["Writes"].replace(b"heap := v.1",
                                         b"heap := v.1, ptr := r.ptr + 1", 1)
    require(changed != code["Writes"], "no pointer mutation")
    log = build("Changed", changed, 1)
    require("Changed.lean:" in log and "error: Type mismatch" in log and "liftHooks h).pushEvent" in log, "unexpected rejection")
    report = dict(format="srbl-x3-effects-v1", status="conditional_composition", pins=pins,
                  production_import_equivalence="open", root=ROOT_CLAIM,
                  dependencies=sorted(used), closed_agreement_rejected=True,
                  assumptions=["The Wasmi caller adapter supplies the settlement caller. Registration uses a fresh matching import.",
                               "Other diagnostic stages, hooks and trap lookup use the typed write sets. Cleanup preserves fixed resources.",
                               "Projected Rust primitives and specialized LLBC paths execute as extracted."],
                  open=["Live host correspondence for the external operations and the generated projections.",
                        "Exceptional control flow, full observation relation and rollback."])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    print(check(args.bundle.resolve(), args.out.resolve()))
