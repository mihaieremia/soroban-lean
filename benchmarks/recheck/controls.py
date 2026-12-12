"""Check the panel comparator on disposable copies of a trusted scorecard."""
import argparse
import json
from pathlib import Path

from compare import PANEL, check_scorecard, require


def controls(panel):
    cases = [
        ("checked", 2, "unsigned"),
        ("independently_accepted", 1, "unsigned"),
        ("exports", 0, "inventory"),
        ("excluded", ["increment"], "inventory"),
        ("review", "approved", "tier"),
        ("summary", "different", "tier"),
    ]
    panel = panel.resolve()
    locked = json.loads(PANEL.read_bytes())["cases"]
    source = (panel / "scorecard.json").read_bytes()
    check_scorecard(panel, json.loads(source), locked)
    for field, value, reason in cases:
        data = json.loads(source)
        target = data if field in data else data["rows"][0]
        target[field] = value
        try:
            check_scorecard(panel, data, locked)
        except ValueError as exc:
            require(reason in str(exc), f"{field} failed for a different reason: {exc}")
            print(f"{field} rejected ({exc})")
        else:
            raise ValueError(f"{field} change went unnoticed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("panel", type=Path)
    controls(parser.parse_args().panel)
