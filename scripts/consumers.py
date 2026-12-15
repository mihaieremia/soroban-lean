"""Check the original consumer contracts without freezing future additions."""
import hashlib
import json
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
BASELINE = ROOT / "baseline/consumers.json"


def digest(data):
    encoded = json.dumps(data, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(encoded).hexdigest()


def contract(path, required=None):
    spec = json.loads(path.read_text())
    lock = json.loads((path.parent / spec["statement_lock"]).read_text())
    # Assumptions are shared per manifest. Preserve their complete original text.
    props = spec["properties"]
    if isinstance(props, list):
        props = {p["id"]: p for p in props}
    rows = {}
    for key in sorted(required or props):
        item = props[key]
        if "proofs" in item:
            names = [entry["theorem"] for entry in item["proofs"]]
        elif "preservation" in item:
            names = [item["initialization"], *item["preservation"].values()]
        else:
            names = [item["theorem"]]
        rows[key] = {"theorems": names, "claim": digest([item, {n: lock["sha256"][n] for n in names}])}
    return {"assumptions": digest(spec["assumptions"]), "properties": rows}


def check():
    baseline = json.loads(BASELINE.read_text())
    examples = runpy.run_path(str(ROOT / "scripts/test_public.py"))["EXAMPLES"]
    for path in baseline["standalone"]:
        if path not in examples or not (ROOT / path).is_file():
            raise ValueError(f"missing standalone example check: {path}")
    for path, spec in baseline["projects"].items():
        current = contract(ROOT / path, spec["properties"])
        if current != spec:
            raise ValueError(f"review changed assumptions, claims or theorem types in {path}")
    print("Original consumer claims, mappings, assumptions and locked types match.")


if __name__ == "__main__":
    try:
        check()
    except (ValueError, KeyError, OSError) as exc:
        sys.exit(str(exc))
