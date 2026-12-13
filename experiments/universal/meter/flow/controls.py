"""Negative controls for the extracted transfer methods."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from check import HERE, ROOT, agree, localize, lower, meter, require


def rejected(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError(f"{fn.__name__} accepted changed evidence")


def controls(base):
    pins = json.loads((HERE / "pins.json").read_text())
    require(json.loads((base / "report.json").read_text())["pins"] == pins, "stale report")
    meter.verify(ROOT, pins["sources"])
    raw = (base / "FlowRaw.lean").read_text()
    data = json.loads((base / "flow.llbc").read_text())
    require(meter.mir_digest(data) == pins["original"], "stale MIR")
    for decl in filter(None, data["translated"]["fun_decls"]):
        if decl["item_meta"]["name"][-1].get("Ident", [""])[0] == "return_fuel_to_host":
            decl["body"] = "Opaque"
    rejected(localize, data)
    rejected(lower, raw.replace("let (cf, _) ←", "let cf ←", 1))
    rejected(agree, raw, raw.replace("def soroban_env_host.budget.BudgetImpl.charge\n",
                                      "def soroban_env_host.budget.BudgetImpl.charge\n  "))
    with TemporaryDirectory() as work:
        lean = Path(work) / "lean"
        shutil.copytree(base / "lean", lean)
        env = dict(os.environ, LEAN_PATH=str(lean), LEAN_NUM_THREADS="2")
        default = lean / "DefaultMethods.lean"
        require(meter.sha(default) == pins["adapted"], "changed adapter")
        original = default.read_text()
        key = "ContractCostType.WasmInsnExec"
        require(original.count(key) == 1, "unexpected settlement calls")
        for changed in (False, True):
            if changed:
                default.write_text(original.replace(key, "ContractCostType.DispatchHostFunction"))
            for name in ("DefaultMethods", "Access", "Transfer"):
                root = lean if name == "DefaultMethods" else HERE
                output = lean / (name + ".olean")
                output.unlink(missing_ok=True)
                result = subprocess.run(
                    ["lake", "env", "lean", "--root=" + str(root), "-o", output, root / (name + ".lean")],
                    cwd=ROOT / "aeneas-bridge", env=env, text=True, timeout=300,
                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                if changed and name == "Transfer":
                    require(result.returncode == 1 and
                            "ProductionFlow.returned depends on unsupported" in result.stdout,
                            "wrong settlement cost index was not rejected by the transfer theorem")
                else:
                    require(result.returncode == 0, f"compilation failed in {name}")
    print("Transfer controls passed. Lean rejected the wrong settlement cost index.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    controls(parser.parse_args().base.resolve())
