"""Rebuild delivery and check the x.3 caller sequence and stale-release control."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
from delivery import check as delivery
from schedule.check import require, sha, statements

MODULES = ("Attached", "OwnedLoan")


def inputs():
    return {str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in (
        HERE / "check.py", *(HERE / (name + ".lean") for name in MODULES),
        HERE.parent / "schedule/check.py", HERE.parent / "delivery/check.py",
        HERE.parent / "delivery/pins.json")}


def finish(out, pins, upstream):
    report = json.loads((upstream / "report.json").read_text())
    require(report["pins"] == json.loads((HERE.parent / "delivery/pins.json").read_text()) and
            report["status"] == "conditional_composition" and
            report["production_import_equivalence"] == "open", "wrong delivery evidence")
    env = dict(os.environ, LEAN_NUM_THREADS="2", CARGO_NET_OFFLINE="true",
               LEAN_PATH=os.pathsep.join(map(str, (out, upstream))))
    env.pop("LEAN_SRC_PATH", None)

    def build(name, code, expected=0):
        src = out / (name + ".lean")
        src.write_text(code)
        log = out / (name + ".log")
        with log.open("w") as stream:
            run = subprocess.run(["lake", "env", "lean", "--root=" + str(out), "-o",
                                  out / (name + ".olean"), src], cwd=ROOT / "aeneas-bridge",
                                 env=env, stdout=stream, stderr=subprocess.STDOUT, timeout=600)
        require(run.returncode == expected, f"unexpected status, see {log}")
        return log.read_text()

    sources = {n: (HERE / (n + ".lean")).read_text() for n in MODULES}
    logs = [build(n, code) for n, code in sources.items()]
    require(statements("\n".join(logs)) == pins["statements"], "ownership theorem drift")
    code = sources["OwnedLoan"]
    stale = code.replace("pair.2.2 (.Ok out.2)", "pair.2.2 (.Ok borrowed)")
    require(stale != code, "missing mutation")
    rejection = build("Stale", stale, 1)
    require("Tactic `rfl` failed" in rejection and "Ownership.finish_eq" in rejection,
            "stale release did not fail the finish proof")
    require(inputs() == pins["sources"], "input changed during replay")
    result = dict(format="srbl-x3-ownership-v1", status="conditional_composition",
                  production_import_equivalence="open", pins=pins,
                  assumptions=["Trusted delivery extraction, representation and token lifetime projection.",
                               "Initial fuel counter and metering flag match the supplied concrete Caller.",
                               "Trace, reports, escalation and error conversion preserve both fields."],
                  open=["Host pointer identity and aliasing beyond projected Store",
                        "Registration, unwind and final callback cleanup"])
    (out / "report.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    return result["status"]


def check(bundle, out, reuse=False):
    pins = json.loads((HERE / "pins.json").read_text())
    require(inputs() == pins["sources"], "changed ownership sources")
    out.mkdir(parents=True)
    upstream = (bundle if reuse else out) / "delivery"
    if not reuse:
        delivery.check(bundle, upstream)
    return finish(out, pins, upstream)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--fresh-parent", action="store_true",
                        help="Use delivery built immediately before this component in the parent run")
    args = parser.parse_args()
    print(check(args.bundle.resolve(), args.out.resolve(), args.fresh_parent))
