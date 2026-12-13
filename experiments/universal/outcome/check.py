"""Conclude a fresh delivery replay with the dispatch success equivalence."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from extension import replay


def check(delivery, out):
    pins = replay(HERE, delivery, out, "Outcome", b"t .refillOk = true", b"t .refillOk = false", "success_path")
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
