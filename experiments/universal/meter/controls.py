"""Run negative controls on a completed meter replay in disposable directories."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from check import HERE, ROOT, adapt, localize, mir_digest, require, sha, statements, verify


def rejects(fn, argument):
    try:
        fn(argument)
    except ValueError:
        return
    raise AssertionError(f"{fn.__name__} accepted changed evidence")


def controls(base):
    pins = json.loads((HERE / "pins.json").read_text())
    require(json.loads((base / "report.json").read_text())["pins"] == pins, "stale report")
    verify(ROOT, pins["sources"])
    data = json.loads((base / "meter.llbc").read_text())
    require(mir_digest(data) == pins["original"], "changed MIR")
    for decl in filter(None, data["translated"]["fun_decls"]):
        if decl["item_meta"]["name"][-1].get("Ident", [""])[0] == "get_wasmi_fuel_remaining":
            decl["body"] = "Opaque"
    rejects(localize, data)
    raw = (base / "Funs.original").read_text()
    rejects(adapt, raw.replace("let over_limit ←", "let over_limit : Bool ←"))
    rejects(adapt, raw + "\nlet (r, ok_or_else_back) ←")
    log = (base / "ProofCharge.log").read_text()
    require("ProductionMeter.charge_refines" in statements(log), "missing charge proof")
    rejects(statements, log + "\n" + log)

    with TemporaryDirectory() as work:
        lean = Path(work) / "lean"
        shutil.copytree(base / "lean", lean)
        env = dict(os.environ, LEAN_PATH=str(lean), LEAN_NUM_THREADS="2")
        source = lean / "Meter/Funs.lean"
        require(sha(source) == pins["adapted"], "changed adapter")
        original = source.read_text()

        def run(src, root, output):
            return subprocess.run(
                ["lake", "env", "lean", "--root=" + str(root), "-o", output, src],
                cwd=ROOT / "aeneas-bridge", env=env, text=True, timeout=300,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

        for changed in (False, True):
            if changed:
                require(original.count(".Ok x => some x") == 1, "wrong writeback location")
                source.write_text(original.replace(".Ok x => some x", ".Ok _ => none"))
            for name in ("Funs", "ProofFuel", "ProofCharge"):
                root = lean if name == "Funs" else HERE
                src = source if name == "Funs" else root / (name + ".lean")
                output = source.with_suffix(".olean") if name == "Funs" else lean / (name + ".olean")
                output.unlink(missing_ok=True)
                result = run(src, root, output)
                if changed and name == "ProofCharge":
                    require(result.returncode == 1 and "Tactic `rfl` failed" in result.stdout and
                            "ProductionMeter.charge_refines depends on unsupported" in result.stdout,
                            "dropping tracker writes was not rejected by the charge theorem")
                else:
                    require(result.returncode == 0, f"compilation failed in {name}")
    print("Meter controls passed. Lean rejected dropped tracker writes.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    controls(parser.parse_args().base.resolve())
