#!/usr/bin/env python3
"""Audit source-pinned model proofs and production correspondence."""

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


def inventory_targets(inventory):
    targets = inventory["targets"]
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
        if not isinstance(names, list) or not names or not all(
            isinstance(name, str) and THEOREM_NAME.fullmatch(name) for name in names
        ):
            raise ValueError(f"invalid theorem list for {target}")
        claim = record.get("correspondence")
        if record["scope"] == "execution":
            if not isinstance(claim, str) or not THEOREM_NAME.fullmatch(claim):
                raise ValueError(f"missing production correspondence theorem for {target}")
        elif "correspondence" in record:
            raise ValueError(f"correspondence theorem requires execution scope for {target}")
    return records


def check_theorems(records, inventory, *, audit_models):
    protocol = inventory["protocol"]
    if type(protocol) is not int or protocol < 0:
        raise ValueError("invalid inventory protocol")
    names = {name for record in records.values() for name in record["theorems"]} if audit_models else set()
    release = (
        f"at {protocol} host {json.dumps(inventory['host_revision'])} "
        f"wasmi {json.dumps(inventory['wasmi'])} wasmparser {json.dumps(inventory['wasmparser'])}"
    )
    execution = {target: record["correspondence"] for target, record in records.items()
                 if record["scope"] == "execution"}
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory(prefix="soroban-lean-audit-") as directory:
        check = Path(directory) / "Audit.lean"
        directives = [f"#audit_soroban_theorem {name}" for name in sorted(names)]
        directives.extend(
            f"#audit_soroban_production_theorem {claim} for {json.dumps(target)} {release}"
            for target, claim in sorted(execution.items())
        )
        check.write_text("\n".join(["import SorobanLean", *directives, ""]))
        subprocess.run(["lake", "env", "lean", str(check)], cwd=ROOT, check=True)
    return len(names | set(execution.values()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check proofs in Lean")
    parser.add_argument("--missing", action="store_true", help="list open target IDs")
    parser.add_argument(
        "--require-complete", action="store_true",
        help="check proofs and require execution-scoped evidence for every target",
    )
    args = parser.parse_args()
    audit_models = args.check or args.require_complete
    try:
        inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
        targets = inventory_targets(inventory)
        records = entries(targets)
        if audit_models or any(record["scope"] == "execution" for record in records.values()):
            checked = check_theorems(records, inventory, audit_models=audit_models)
            print(f"Audited {checked} distinct theorem declarations")
    except (KeyError, ValueError, OSError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"Coverage audit failed: {error}\n")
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
