"""Conclude a fresh delivery replay with the lifecycle gate proof."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from extension import replay


def check(delivery, out):
    pins = replay(HERE, delivery, out, "Hook", b'"get_ledger_sequence" []', b'"different_name" []',
                  "TraceCells.selected", imports=("tracecells", "lifecycle"))
    report = dict(format="srbl-x3-hook-v1", status="conditional_segment", pins=pins,
                  production_import_equivalence="open",
                  assumptions=["Freshly compiled delivery, trace cell and lifecycle premises.",
                               "No intervening mutation between the gate and secondary shared borrow.",
                               "The callback returns with a positive guard count. Its effects are parameters."],
                  open=["Host representation, concrete callback effects and unwinding."])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--delivery", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    print(check(args.delivery.resolve(), args.out.resolve()))
