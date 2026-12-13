"""Conclude a fresh delivery replay with the dispatch success equivalence."""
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


def check(delivery, out):
    pins = json.loads((HERE / "pins.json").read_text())
    parent = json.loads((delivery / "report.json").read_text())
    expected = (HERE.parent / "delivery/pins.json").read_bytes()
    require(sha(expected) == pins["parent"] and parent["pins"] == json.loads(expected)
            and parent["production_import_equivalence"] == "open", "stale delivery replay")
    for name, digest in parent["pins"]["modules"].items():
        require(sha((delivery / (name + ".lean")).read_bytes()) == digest, "changed " + name)
    code = (HERE / "Outcome.lean").read_bytes()
    require(sha(code) == pins["source"], "changed outcome proof")
    out.mkdir(parents=True)
    env = dict(os.environ, LEAN_NUM_THREADS="2", CARGO_NET_OFFLINE="true", LEAN_PATH=str(delivery))
    env.pop("LEAN_SRC_PATH", None)

    def compile_source(name, source, status):
        path = out / (name + ".lean")
        path.write_bytes(source)
        log = out / (name + ".log")
        with log.open("w") as stream:
            result = subprocess.run(["lake", "env", "lean", "--root=" + str(out), path],
                                    cwd=ROOT / "aeneas-bridge", env=env, stdout=stream,
                                    stderr=subprocess.STDOUT, timeout=600)
        require(result.returncode == status, "unexpected status in " + str(log))
        return log.read_text()

    require(statements(compile_source("Outcome", code, 0)) == pins["statements"], "statement drift")
    changed = code.replace(b"t .refillOk = true", b"t .refillOk = false", 1)
    require(changed != code, "missing refill check")
    log = compile_source("Changed", changed, 1)
    require("unsolved goals" in log and "success_path" in log, "wrong control rejection")
    report = dict(format="srbl-x3-outcome-v1", status="conditional_segment", pins=pins,
                  production_import_equivalence="open",
                  assumptions=["Requires the freshly compiled delivery modules from this run.",
                               "The success classification uses scheduled guard observations.",
                               "Inherits the callback, extraction and state assumptions of delivery."],
                  open=["Live dispatch branch observations and exact errors, effects and cleanup."])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--delivery", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    print(check(args.delivery.resolve(), args.out.resolve()))
