#!/usr/bin/env python3
"""Compare a linked vault and token on the pinned Stellar host and Lean."""

import argparse
import json
from pathlib import Path
import subprocess

from test_linked_contracts import check_sequence, failure, success, val
from test_vm import ROOT, run_json


def cases(replay_proof=False):
    source = "address:source"
    other = "address:other"
    vault = "self"
    token = "callee"
    void = success(val("void", ""))
    unauthorized = failure("Auth", "InvalidAction")

    def u32(value):
        return f"u32:{value}"

    def step(name, args, result, grants=None):
        auth = "" if grants is None else json.dumps(grants, separators=(",", ":")) + "@"
        return f"{name}@{auth}{','.join(args)}", {"result": result, "events": []}

    def authorized_step(name, amount, result, *, child_amount=None, root=True):
        args = [source, token, amount]
        children = []
        if child_amount is not None:
            children.append({
                "target": token,
                "function": "transfer",
                "args": [source, vault, child_amount],
                "children": [],
            })
        grants = [{"target": vault, "function": name, "args": args, "children": children}]
        return step(name, args, result, grants if root else None)

    def balances(source_balance, vault_balance, shares, other_balance=8):
        for name, args, expected in (
            ("balance", [token, source], source_balance),
            ("balance", [token, vault], vault_balance),
            ("balance", [token, other], other_balance),
            ("shares", [source], shares),
            ("shares", [other], 0),
        ):
            yield step(name, args, success(val("u32", str(expected))))

    if replay_proof:
        # Reach the theorem's initialized state through the fixture's public calls.
        yield step("seed", [token, source, u32(110)], void)
        yield authorized_step("deposit", u32(10), void, child_amount=u32(10))
        yield from balances(100, 10, 10, other_balance=0)
        yield authorized_step("deposit", u32(25), void, child_amount=u32(25))
        yield from balances(75, 35, 35, other_balance=0)
        yield authorized_step("deposit", u32(5), unauthorized)
        yield from balances(75, 35, 35, other_balance=0)
        yield authorized_step("abort", u32(5), failure("Contract", 43), child_amount=u32(5))
        yield from balances(75, 35, 35, other_balance=0)
        yield authorized_step("withdraw", u32(7), void)
        yield from balances(82, 28, 28, other_balance=0)
        return

    yield from balances(0, 0, 0, other_balance=0)
    yield step("seed", [token, source, u32(100)], void)
    yield step("seed", [token, other, u32(8)], void)
    yield authorized_step("deposit", u32(25), unauthorized, root=False)
    yield authorized_step("deposit", u32(25), unauthorized)
    yield authorized_step("deposit", u32(25), unauthorized, child_amount=u32(24))
    yield from balances(100, 0, 0)

    yield authorized_step("deposit", u32(25), void, child_amount=u32(25))
    yield from balances(75, 25, 25)

    yield authorized_step("abort", u32(10), failure("Contract", 43), child_amount=u32(10))
    yield authorized_step("deposit", u32(100), failure("Contract", 40), child_amount=u32(100))
    yield from balances(75, 25, 25)

    # The token authorizes the vault as its immediate invoker on withdrawal.
    yield authorized_step("withdraw", u32(7), void)
    yield authorized_step("withdraw", u32(19), failure("Contract", 46))
    yield from balances(82, 18, 18)

    max_u32 = (1 << 32) - 1
    yield step("seed", [token, source, u32(max_u32)], void)
    yield authorized_step("withdraw", u32(1), failure("Contract", 41))
    yield authorized_step("deposit", u32(max_u32), failure("Contract", 42), child_amount=u32(max_u32))
    yield authorized_step("deposit", "u64:1", failure("Contract", 44), child_amount="u64:1")
    yield from balances(max_u32, 18, 18)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--vault", type=Path, required=True)
    parser.add_argument("--token", type=Path, required=True)
    parser.add_argument("--oracle", type=Path, required=True)
    parser.add_argument("--lean", type=Path, required=True)
    args = parser.parse_args()

    inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
    pinned = {key: inventory[key] for key in ("protocol", "host_revision")}
    sequences = [list(cases()), list(cases(replay_proof=True))]
    try:
        version = run_json(args.oracle, "--version")
        if version != pinned:
            raise ValueError(f"oracle provenance differs from the pinned host: {version!r}")
        for vectors in sequences:
            for runner in (args.oracle, args.lean):
                check_sequence(runner, args.vault, args.token, vectors)
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        if isinstance(error, subprocess.CalledProcessError):
            detail = error.stderr or error.stdout
        else:
            detail = str(error)
        parser.exit(1, f"{detail or type(error).__name__}\n")
    count = sum(map(len, sequences))
    print(f"Lean and the pinned host matched {count} linked token-vault invocation results")


if __name__ == "__main__":
    main()
