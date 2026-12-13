"""Combine the typed dispatch execution, scheduled model and projected machine."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from extension import replay

IMPORTS = ("dataflow", "tracecells", "lifecycle", "hook", "escalation", "representation")


def check(delivery, out):
    pins = replay(HERE, delivery, out, "Correspondence", b"final.hostStrong ptr = count",
                  b"final.hostStrong ptr = count + 1", "Correspondence.balanced_dispatch",
                  imports=IMPORTS, failure="type mismatch")
    report = dict(format="srbl-x3-correspondence-v1", status="conditional_composition", pins=pins,
                  production_import_equivalence="open",
                  assumptions=["Typed allocations, live root and room for the Host handle clone.",
                               "The external operations satisfy Related and preserve allocation identity.",
                               "Projected diagnostics, callbacks, budget errors and cleanup commute.",
                               "The typed state and callback projections and their translations are trusted."],
                  open=["Live Rust execution and pointer representation, callback behavior and abnormal exits.",
                        "Diagnostic state changes and cleanup across the outer rollback boundary."])
    (out / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report["status"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--delivery", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    print(check(args.delivery.resolve(), args.out.resolve()))
