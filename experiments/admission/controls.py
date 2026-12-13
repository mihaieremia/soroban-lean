"""Negative controls on a completed replay. Never mutate the evidence directory."""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import HERE, ROOT, VERSIONS, digest, lower, require, statements, verify_mir


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError(f"{fn.__name__} accepted changed evidence")


def controls(base):
    pins = json.loads((HERE / "pins.json").read_text())
    require(json.loads((base / "report.json").read_text())["pins"] == pins, "stale report")
    for version in VERSIONS:
        out = base / version
        lock = pins["versions"][version]
        raw = (out / "Raw.lean").read_text()
        require(lower.lower(raw) == (out / "Admission.lean").read_text(), "stale extraction")
        reject(lower.lower, raw + "\ntheorem extra : True := by sorry\n")
        reject(lower.lower, raw + "\naxiom extra : False\n")
        mir = json.loads((out / "admission.llbc").read_text())
        require(verify_mir(mir, version) == lock["mir"], "stale MIR")
        reject(verify_mir, mir, "0.0.0")
        for decl in filter(None, mir["translated"]["fun_decls"]):
            if decl["item_meta"]["name"][-1].get("Ident", [""])[0] == "is_good":
                decl["body"] = "Opaque"
        reject(verify_mir, mir, version)
        log = (out / "Check.log").read_text()
        require("Adm.correct" in statements(log), "missing validation theorem")
        reject(statements, log + "\n" + log)
        native = out / "Native.lean"
        require(digest(native) == lock["native"], "stale probe")
        with TemporaryDirectory() as tmp:
            src = Path(tmp) / "Changed.lean"
            env = dict(os.environ, LEAN_PATH=str(out), LEAN_NUM_THREADS="3")
            for changed in (False, True):
                code = native.read_text()
                if changed:
                    code = code.replace(".ok .False,", ".ok .True,", 1)
                src.write_text(code)
                result = subprocess.run(
                    ["lake", "env", "lean", "--root=" + tmp, src],
                    cwd=ROOT / "aeneas-bridge", env=env, text=True, timeout=180,
                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                if changed:
                    require(result.returncode == 1 and "Tactic `rfl` failed" in result.stdout,
                            "expected tag mismatch was not rejected by Lean")
                else:
                    require(result.returncode == 0, "positive control failed")
        print(version, "negative controls passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    controls(parser.parse_args().base.resolve())
