"""Recompile the guest and require failures for changed call and charge ordering."""
import argparse
import os
from pathlib import Path
import subprocess

from check import HERE, ROOT, require


def controls(evidence, out):
    out.mkdir(parents=True)
    env = dict(os.environ, LEAN_NUM_THREADS="3")
    paths = [out, evidence, evidence / "ledger", evidence / "ledger/extraction",
             evidence / "abi/30.0.1", evidence / "budget/lean"]
    env["LEAN_PATH"] = os.pathsep.join(map(str, paths))

    def compile_one(module, label, old="", new=""):
        source = (HERE / (module + ".lean")).read_text()
        if old:
            require(source.count(old) == 1, "control no longer targets a unique expression")
            source = source.replace(old, new)
        path = out / (module + ".lean")
        path.write_text(source)
        log = out / (label + ".log")
        cmd = ["lake", "--dir", ROOT / "aeneas-bridge", "env", "lean", "--root=" + str(out)]
        if not old:
            cmd.extend(["-o", out / (module + ".olean")])
        with log.open("w") as stream:
            proc = subprocess.run([*cmd, path], cwd=ROOT, env=env, stdout=stream,
                                  stderr=subprocess.STDOUT, timeout=300)
        if old:
            theorem = "guest_agrees" if module == "GuestOutcome" else "settled_agrees"
            text = log.read_text()
            require(proc.returncode != 0 and f"LedgerIntegration.{theorem} uses [sorryAx]" in text
                    and "unknown identifier" not in text.lower(), f"unexpected rejection: {log}")
        else:
            require(proc.returncode == 0, f"baseline failed: {log}")
        print(label, "rejected" if old else "passed")

    compile_one("GuestOutcome", "guest")
    compile_one("Settlement", "settlement")
    compile_one("GuestOutcome", "stale-budget", "← execute info second q", "← execute info second p")
    compile_one("GuestOutcome", "wrong-input", "guest seq.bv", "guest (0 : Value.Word)")
    compile_one("Settlement", "wrong-fuel",
                "← series q [encode {cost := .WasmInsnExec, count := tail}]",
                "← series q [encode {cost := .WasmInsnExec, count := first}]")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    controls(args.evidence.resolve(), args.out.resolve())
