"""Reject mismatched tracker shapes and swapped cost discriminants using Lean."""
import argparse
import os
from pathlib import Path
import subprocess

from check import ROOT, HERE, require
import tracker


def controls(evidence, out):
    out.mkdir(parents=True)
    source = tracker.generate(evidence / "budget/metadata.log")
    require(source == (evidence / "Tracker.lean").read_text(), "tracker evidence drift")
    line = "| .WasmInsnExec => (.WasmInsnExec, false)"
    require(source.count(line) == 1, "unexpected fuel shape")
    for case, replacement in {
        "original": line,
        "shape": line.replace("false", "true"),
        "index": line.replace("(.WasmInsnExec", "(.DispatchHostFunction"),
    }.items():
        work = out / case
        work.mkdir()
        (work / "Tracker.lean").write_text(source.replace(line, replacement))
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [work, evidence / "budget/lean"])),
                   LEAN_NUM_THREADS="3")
        for module, base in (("Tracker", work), ("Rates", HERE)):
            log = work / (module + ".log")
            with log.open("w") as stream:
                proc = subprocess.run(["lake", "--dir", ROOT / "aeneas-bridge", "env", "lean",
                                       "--root=" + str(base), "-o", work / (module + ".olean"),
                                       base / (module + ".lean")], cwd=ROOT, env=env, stdout=stream,
                                      stderr=subprocess.STDOUT, timeout=300)
            if case == "original" or module == "Tracker":
                require(proc.returncode == 0, f"invalid control setup: {log}")
            else:
                message = log.read_text()
                require(proc.returncode != 0 and "Tactic `decide` proved" in message and
                        "Meter.Cost.WasmInsnExec" in message and "is false" in message,
                        f"expected failed fuel alignment proof: {log}")
        print(case, "passed" if case == "original" else "rejected")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    controls(args.evidence.resolve(), args.out.resolve())
