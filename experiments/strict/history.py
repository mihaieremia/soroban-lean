"""Recheck supply history and reject a different i128 field in the registry fixture."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "cli"))
from srbl_core.execution import require
from srbl_core.invariant_compiler import check_contract


def check(run, out):
    bindings = json.loads((run / "stateful/0/bindings/report.json").read_text())
    scan = json.loads((run / "scan/report.json").read_text())
    spec = json.loads(Path(__file__).with_name("invariants.json").read_text())
    report = check_contract(spec, sorted(bindings["endpoints"]), out, ROOT, bindings=bindings, scan=scan)
    deps = report["dependencies"]["SupplyBinding.edit_history"]
    require(report["model_replay"]["status"] == "passed" and
            report["storage_composition"]["correspondence"] == "open" and
            "SupplyBinding.reconciliation_iff" in deps["edges"] and
            "SorobanLean.SDK.SupplyLedger.history" in deps["imports"], "missing checked history")
    source = (out / "Invariant.lean").read_text()
    original = "fun p => p.f_balance.toInt"
    require(source.count(original) == 1, "unexpected supply projection")
    wrong = out / "WrongField.lean"
    wrong.write_text(source.replace(original, "fun p => p.f_rewards.toInt"))
    log = out / "wrong-field.log"
    with log.open("w") as stream:
        result = subprocess.run(["lake", "env", "lean", "--root", out, wrong], cwd=ROOT, timeout=300,
                                stdout=stream, stderr=subprocess.STDOUT)
    diagnostic = log.read_text().split("error:", 2)
    require(result.returncode == 1 and len(diagnostic) >= 2 and
            all(t in diagnostic[1] for t in ("Type mismatch", "f_balance", "f_rewards")),
            "expected rejection at the balance/rewards mismatch")
    print(f'{len(report["statements"])} model statements replayed, wrong field rejected')


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    check(args.run.resolve(), args.out.resolve())
