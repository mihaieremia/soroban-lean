#!/usr/bin/env python3
"""Compare authorized wide-integer storage sequences on the pinned host and Lean."""

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess

from test_auth import DENIED
from test_int256 import ARITH_DOMAIN, MAX_U256, ok, typed
from test_vm import ROOT, run_json


KEY = (1 << 56) + 17
OTHER_KEY = 18
WIDE = (1 << 200) + 42
OTHER_WIDE = (1 << 127) + 3


@dataclass(frozen=True)
class Call:
    label: str
    export: str
    grants: tuple[str, ...]
    args: tuple[str, ...]
    expected: dict

    def wire(self):
        grants = "|".join(self.grants) if self.grants else "-"
        return f"{self.export}@{grants}@{','.join(self.args)}"


def read(label, key, expected):
    return Call(label, "read", (), (typed("u64", key),), ok("u256", expected))


def update_args(key, amount, owner="source"):
    return (typed("address", owner), typed("u64", key), typed("u256", amount))


def grant(export, args):
    return f"{export}={','.join(args)}"


def update(label, export, key, amount, expected, *, owner="source", grants=None):
    args = update_args(key, amount, owner)
    if grants is None:
        grants = (grant(export, args),)
    result = ok("u256", expected) if isinstance(expected, int) else expected
    return Call(label, export, grants, args, result)


def authorization_cases():
    args = update_args(KEY, WIDE)
    smaller = update_args(KEY, 7)
    return (
        read("uninitialized balance", KEY, 0),
        update("accept exact U256 grant", "credit", KEY, WIDE, WIDE),
        read("first credit persisted", KEY, WIDE),
        read("separate key is untouched", OTHER_KEY, 0),
        update("grant from prior successful call is absent", "credit", KEY, WIDE, DENIED,
               grants=()),
        update("deny different wide amount", "credit", KEY, WIDE, DENIED,
               grants=(grant("credit", update_args(KEY, WIDE + 1)),)),
        update("deny signed value with the same bits", "credit", KEY, WIDE, DENIED,
               grants=(grant("credit", (*args[:2], typed("i256", WIDE))),)),
        update("deny u64 tag for the same small amount", "credit", KEY, 7, DENIED,
               grants=(grant("credit", (*smaller[:2], "u64:7")),)),
        update("deny grant for a different key", "credit", KEY, WIDE, DENIED,
               grants=(grant("credit", update_args(OTHER_KEY, WIDE)),)),
        update("deny grant with reordered arguments", "credit", KEY, WIDE, DENIED,
               grants=(grant("credit", (args[0], args[2], args[1])),)),
        update("deny grant with incomplete arguments", "credit", KEY, WIDE, DENIED,
               grants=(grant("credit", args[:2]),)),
        update("deny grant with empty arguments", "credit", KEY, WIDE, DENIED,
               grants=(grant("credit", ()),)),
        update("deny mismatched actor argument", "credit", KEY, WIDE, DENIED,
               grants=(grant("credit", update_args(KEY, WIDE, "other")),)),
        update("deny another account with matching arguments", "credit", KEY, WIDE, DENIED,
               owner="other"),
        update("deny grant for another function", "credit", KEY, WIDE, DENIED,
               grants=(grant("late_auth", args),)),
        read("denials preserved the balance", KEY, WIDE),
        update("accept matching grant among multiple entries", "credit", KEY, OTHER_WIDE,
               WIDE + OTHER_WIDE,
               grants=(grant("credit", args), grant("credit", update_args(KEY, OTHER_WIDE)))),
        update("accept a fresh matching grant again", "credit", KEY, OTHER_WIDE,
               WIDE + 2 * OTHER_WIDE),
        read("later credits persisted", KEY, WIDE + 2 * OTHER_WIDE),
    )


def projection_cases():
    export = "credit_projected"
    projected = (grant(export, (typed("u256", WIDE),)),)
    return (
        read("uninitialized projected balance", KEY, 0),
        update("accept exact amount-only grant", export, KEY, WIDE, WIDE, grants=projected),
        update("same amount grant accepts another key", export, OTHER_KEY, WIDE, WIDE,
               grants=projected),
        read("projected update persisted on the first key", KEY, WIDE),
        read("projected update persisted on the other key", OTHER_KEY, WIDE),
        update("deny full argument list for amount-only auth", export, KEY, WIDE, DENIED,
               grants=(grant(export, update_args(KEY, WIDE)),)),
        update("deny when only the high amount limb differs", export, KEY, WIDE, DENIED,
               grants=(grant(export, (typed("u256", WIDE + (1 << 192)),)),)),
        update("deny I256 with the same projected bits", export, KEY, WIDE, DENIED,
               grants=(grant(export, (typed("i256", WIDE),)),)),
        update("deny U64 with the same small value", export, KEY, 7, DENIED,
               grants=(grant(export, ("u64:7",)),)),
        update("deny missing projected amount", export, KEY, WIDE, DENIED,
               grants=(grant(export, ()),)),
        update("deny projected grant for another frame", export, KEY, WIDE, DENIED,
               grants=(grant("credit", (typed("u256", WIDE),)),)),
        update("projected grant still requires source account", export, KEY, WIDE, DENIED,
               owner="other", grants=projected),
        update("projected grant expires after invocation", export, KEY, WIDE, DENIED, grants=()),
        read("projected denials preserved the first key", KEY, WIDE),
    )


def rollback_cases():
    return (
        update("late auth denied on absent key", "late_auth", KEY, WIDE, DENIED, grants=()),
        read("new entry rolled back after auth failure", KEY, 0),
        update("late auth commits with an exact grant", "late_auth", KEY, WIDE, WIDE),
        read("authorized late write persisted", KEY, WIDE),
        update("late auth denied on existing key", "late_auth", KEY, OTHER_WIDE, DENIED,
               grants=(grant("late_auth", update_args(KEY, WIDE)),)),
        read("prior entry restored after late auth failure", KEY, WIDE),
        update("authorized late arithmetic overflow", "late_overflow", KEY, MAX_U256,
               ARITH_DOMAIN),
        read("prior entry restored after arithmetic fault", KEY, WIDE),
        update("failed call's grant does not authorize next call", "late_overflow", KEY, MAX_U256,
               DENIED, grants=()),
        read("balance unchanged without a new grant", KEY, WIDE),
        update("new entry rolled back after arithmetic fault", "late_overflow", OTHER_KEY,
               MAX_U256, ARITH_DOMAIN),
        read("failed creation leaves the other key absent", OTHER_KEY, 0),
        update("nonoverflowing late arithmetic commits", "late_overflow", OTHER_KEY, MAX_U256 - 1,
               MAX_U256),
        read("arithmetic result differs from persisted value", OTHER_KEY, MAX_U256 - 1),
        update("guarded credit succeeds after faults", "credit", KEY, OTHER_WIDE, WIDE + OTHER_WIDE),
        read("guarded credit persisted after faults", KEY, WIDE + OTHER_WIDE),
    )


def check_sequence(binary, wasm, cases):
    command = [str(binary.resolve()), "--ledger", str(wasm.resolve())]
    command.extend(case.wire() for case in cases)
    completed = subprocess.run(command, capture_output=True, check=True, text=True, timeout=30)
    results = json.loads(completed.stdout)
    if not isinstance(results, list) or len(results) != len(cases):
        raise ValueError(f"{binary.name}: expected {len(cases)} results, got {results!r}")
    for index, (result, case) in enumerate(zip(results, cases), 1):
        if result != case.expected:
            raise ValueError(
                f"{binary.name}, step {index} ({case.label}): "
                f"expected {case.expected!r}, got {result!r}"
            )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, required=True, help="compiled authorized-ledger fixture")
    parser.add_argument("--oracle", type=Path, required=True, help="soroban-host-oracle binary")
    parser.add_argument("--lean", type=Path, required=True, help="soroban-vm binary")
    args = parser.parse_args()
    inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
    expected_version = {key: inventory[key] for key in ("protocol", "host_revision")}
    try:
        version = run_json(args.oracle, "--version")
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        parser.exit(1, f"could not verify oracle provenance: {error}\n")
    if version != expected_version:
        parser.exit(1, f"oracle provenance differs from the pinned host: {version!r}\n")

    scenario_groups = (
        ("full-frame authorization and persistence", authorization_cases()),
        ("amount-only authorization", projection_cases()),
        ("rollback of tentative writes", rollback_cases()),
    )
    for scenario, cases in scenario_groups:
        try:
            for binary in (args.oracle, args.lean):
                check_sequence(binary, args.wasm, cases)
        except (OSError, subprocess.SubprocessError, ValueError) as error:
            detail = error.stderr if isinstance(error, subprocess.CalledProcessError) else str(error)
            parser.exit(1, f"{scenario}: {detail or error}\n")
        print(f"{scenario}: matched {len(cases)} steps")
    total = sum(len(cases) for _, cases in scenario_groups)
    print(f"Lean and the pinned host matched {total} authorized-ledger sequence steps")


if __name__ == "__main__":
    main()
