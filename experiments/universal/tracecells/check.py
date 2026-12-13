"""Conclude a fresh delivery replay with the trace cell proof."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from extension import replay


def check(delivery, out):
    pins = replay(HERE, delivery, out, "Cells", b"hookFlag := c.hookFlag - 1",
                  b"hookFlag := c.hookFlag", "TraceCells.restored")
    report = dict(format="srbl-x3-tracecells-v1", status="conditional_segment", pins=pins,
                  production_import_equivalence="open",
                  assumptions=["Requires the freshly compiled delivery modules from this run.",
                               "Distinct RefCell counters use the shared signed 64-bit borrow rule.",
                               "Dropping the borrow error has no visible state effect. No unwinding.",
                               "Hook callbacks and remaining delivery effects commute with projection."],
                  open=["Live host field binding, secondary hook borrow and callback effects."])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--delivery", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    print(check(args.delivery.resolve(), args.out.resolve()))
