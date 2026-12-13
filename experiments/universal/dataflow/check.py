"""Recompile the projected dispatch executor against the scheduled getter and check their equality."""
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

DEPS = ("delivery", "tracecells", "lifecycle", "hook", "escalation", "operands")
GRAPH = ("Operands", "Normal", "Generated", "OperandProof")
PROOFS = ("Data", "Connect", "Integrated")


def sources(bundle):
    for name in GRAPH + PROOFS:
        src = bundle / "operands" if name in GRAPH else HERE
        yield name, (src / (name + ".lean")).read_bytes()


def check(bundle, out):
    pins = json.loads((HERE / "pins.json").read_text())
    for dep in DEPS:
        report = json.loads((bundle / dep / "report.json").read_text())
        frozen = (HERE.parent / dep / "pins.json").read_bytes()
        require(report["pins"] == json.loads(frozen) and sha(frozen) == pins["imports"][dep]
                and report["production_import_equivalence"] == "open", "stale " + dep)
    code = dict(sources(bundle))
    require({k: sha(v) for k, v in code.items()} == pins["modules"], "module drift")
    out.mkdir(parents=True)
    path = os.pathsep.join(map(str, [out, *(bundle / k for k in DEPS if k != "operands")]))
    env = dict(os.environ, LEAN_NUM_THREADS="2", CARGO_NET_OFFLINE="true", LEAN_PATH=path)
    env.pop("LEAN_SRC_PATH", None)

    def build(name, source, expected=0):
        src = out / (name + ".lean")
        src.write_bytes(source)
        log = out / (name + ".log")
        with log.open("w") as stream:
            result = subprocess.run(["lake", "env", "lean", "--root=" + str(out), "-o",
                                     out / (name + ".olean"), src], env=env, cwd=ROOT / "aeneas-bridge",
                                    timeout=900, stdout=stream, stderr=subprocess.STDOUT)
        require(result.returncode == expected, "unexpected status in " + str(log))
        return log.read_text()

    logs = {name: build(name, src) for name, src in code.items()}
    require(statements("\n".join(logs[name] for name in PROOFS)) == pins["statements"], "statement drift")
    bad = code["Connect"].replace(b"refill i (.ok (Value.fromU32 n))", b"refill i (.ok 0)", 1)
    require(bad != code["Connect"], "missing return mutation")
    log = build("Changed", bad, 1)
    require("process_eq" in log and "type mismatch" in log.lower(), "wrong failure for altered return")
    report = dict(format="srbl-x3-dataflow-v1", status="conditional_composition", pins=pins,
                  production_import_equivalence="open",
                  assumptions=["Typed callback and lifecycle projections, with the root host represented by the state.",
                               "The generated graph uses the projected meter state as the source of fuel.",
                               "The getters, typed conversion and marshal proofs apply on the reached U32 path.",
                               "Diagnostics, dynamic hooks, charge errors and cleanup commute with projection."],
                  open=["Pointer representation and store attachment across the full execution.",
                        "Host handle counts, callback and cleanup effects, exceptional paths and rollback."])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    print(check(args.bundle.resolve(), args.out.resolve()))
