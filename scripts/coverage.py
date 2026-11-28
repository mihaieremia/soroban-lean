#!/usr/bin/env python3
"""Report source-pinned coverage and check that registered evidence exists in Lean."""

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
THEOREM_NAME = re.compile(r"SorobanLean(?:\.[A-Za-z_][A-Za-z_0-9']*)+")
SCOPES = ("model", "execution")


def inventory():
    path = ROOT / "coverage" / "protocol-30.json"
    targets = json.loads(path.read_text())["targets"]
    names = [target["id"] for target in targets]
    if len(set(names)) != len(names):
        raise ValueError("protocol inventory contains duplicate target IDs")
    return {target["id"]: target for target in targets if target["eligible"]}


def entries(targets):
    path = ROOT / "coverage" / "proofs.json"
    records = json.loads(path.read_text())
    for target, record in records.items():
        if target not in targets:
            raise ValueError(f"unknown or ineligible target {target}")
        if record.get("scope") not in SCOPES:
            raise ValueError(f"invalid proof scope for {target}")
        names = record.get("theorems")
        if not names or not all(THEOREM_NAME.fullmatch(name) for name in names):
            raise ValueError(f"invalid theorem list for {target}")
    return records


def check_theorems(records):
    names = sorted({name for record in records.values() for name in record["theorems"]})
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory(prefix="soroban-lean-audit-") as directory:
        check = Path(directory) / "Audit.lean"
        directives = [f"#audit_soroban_theorem {name}" for name in names]
        check.write_text("\n".join(["import SorobanLean", *directives, ""]))
        subprocess.run(["lake", "env", "lean", str(check)], cwd=ROOT, check=True)
    return len(names)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check proofs in Lean")
    parser.add_argument("--missing", action="store_true", help="list open target IDs")
    parser.add_argument(
        "--require-complete", action="store_true",
        help="check proofs and require execution-scoped evidence for every target",
    )
    args = parser.parse_args()
    targets = inventory()
    records = entries(targets)
    if args.check or args.require_complete:
        checked = check_theorems(records)
        print(f"Audited {checked} distinct theorem declarations")
    totals = Counter(target.split(":", 1)[0] for target in targets)
    print("Surface     Targets   Model only   Execution")
    for surface, count in sorted(totals.items()):
        scopes = Counter(
            record["scope"]
            for target, record in records.items()
            if target.startswith(f"{surface}:")
        )
        print(f"{surface:<12}{count:>7}{scopes['model']:>13}{scopes['execution']:>12}")
    remaining = [
        target for target in sorted(targets)
        if records.get(target, {}).get("scope") != "execution"
    ]
    if args.missing:
        for target in remaining:
            print(target, records.get(target, {}).get("scope", "missing"))
    if args.require_complete and remaining:
        parser.exit(1, f"Execution evidence still required for {len(remaining)} targets\n")


if __name__ == "__main__":
    main()
