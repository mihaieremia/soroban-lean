#!/usr/bin/env python3
"""Compare the remaining native Stellar Asset Contract handlers with Lean."""

import argparse
import json
from pathlib import Path
import subprocess

from test_linked_contracts import failure, success, val
from test_linked_sac import (
    ABSENT,
    ACCOUNT,
    DENIED,
    ISSUER,
    OTHER,
    SELF,
    SOURCE,
    VOID,
    address_value,
    asset_signature,
    check_cases,
    node,
)
from test_vm import ROOT, run_json


def quantity(amount):
    return f"i128:{amount}"


def flag(value):
    return f"bool:{str(value).lower()}"


class Fixture:
    def __init__(self, mode):
        self.asset_id, self.name, _ = asset_signature(mode)

    def call(self, method, args, result=VOID, *, signed=False, event=None, abort=False):
        grants = [node("asset", method, args)] if signed else []
        auth = json.dumps(grants, separators=(",", ":")) + "@" if grants else ""
        export = "abort4" if abort else f"call{len(args)}"
        wire = ",".join(("asset", f"symbol:{method}", *args))
        return f"{export}@{auth}{wire}", {
            "result": result,
            "events": [event] if event is not None else [],
        }

    def event(self, name, addresses, data):
        return {
            "type": "contract",
            "contract_id": self.asset_id,
            "topics": [val("symbol", name), *map(address_value, addresses), val("string", self.name)],
            "data": data,
        }

    def allowance(self, owner, amount):
        return self.call("allowance", [owner, SELF], success(val("i128", str(amount))))

    def balance(self, owner, amount):
        return self.call("balance", [owner], success(val("i128", str(amount))))

    def approve(self, owner, amount, live_until, *, result=VOID, signed=True):
        event = self.event("approve", [owner, SELF], val("vec", [
            val("i128", str(amount)), val("u32", str(live_until)),
        ])) if result == VOID else None
        return self.call("approve", [owner, SELF, quantity(amount), f"u32:{live_until}"],
                         result, signed=signed, event=event)

    def transfer_from(self, owner, to, amount, *, spender=SELF, result=VOID, abort=False):
        event = self.event("transfer", [owner, to], val("i128", str(amount))) if result == VOID else None
        return self.call("transfer_from", [spender, owner, to, quantity(amount)], result,
                         event=event, abort=abort)

    def burn(self, owner, amount, *, delegated=False, result=VOID, signed=False):
        args = [SELF, owner, quantity(amount)] if delegated else [owner, quantity(amount)]
        event = self.event("burn", [owner], val("i128", str(amount))) if result == VOID else None
        return self.call("burn_from" if delegated else "burn", args, result, signed=signed, event=event)

    def clawback(self, owner, amount, *, result=VOID, signed=True):
        event = self.event("clawback", [owner], val("i128", str(amount))) if result == VOID else None
        return self.call("clawback", [owner, quantity(amount)], result, signed=signed, event=event)

    def authorize(self, owner, enabled, *, result=VOID, signed=True):
        event = self.event("set_authorized", [owner], val("bool", flag(enabled)[5:])) if result == VOID else None
        return self.call("set_authorized", [owner, flag(enabled)], result, signed=signed, event=event)

    def authorized(self, owner, enabled):
        return self.call("authorized", [owner], success(val("bool", flag(enabled)[5:])))

    def mint(self, to, amount, *, result=VOID, signed=True):
        event = self.event("mint", [to], val("i128", str(amount))) if result == VOID else None
        return self.call("mint", [to, quantity(amount)], result, signed=signed, event=event)

    def set_admin(self, old, new, *, result=VOID, signed=True):
        event = self.event("set_admin", [old], address_value(new)) if result == VOID else None
        return self.call("set_admin", [new], result, signed=signed, event=event)

    def admin(self, owner):
        return self.call("admin", [], success(address_value(owner)))


def native_cases(f):
    yield f.allowance(SOURCE, 0)
    yield f.transfer_from(SOURCE, OTHER, 1, result=failure("Contract", 9))
    yield f.approve(SOURCE, 0, 999)
    yield f.allowance(SOURCE, 0)
    yield f.approve(SOURCE, -1, 100, result=failure("Contract", 8), signed=False)
    yield f.approve(SOURCE, 100, 100, result=DENIED, signed=False)
    yield f.approve(SOURCE, 100, 6312000, result=failure("Contract", 9))
    yield f.approve(SOURCE, 100, 100)
    yield f.transfer_from(SOURCE, OTHER, 17)
    yield f.allowance(SOURCE, 83)
    yield f.balance(SOURCE, 983)
    yield f.balance(OTHER, 217)
    yield f.transfer_from(SOURCE, OTHER, 13, result=failure("Contract", 43), abort=True)
    yield f.allowance(SOURCE, 83)
    yield f.balance(SOURCE, 983)
    yield f.balance(OTHER, 217)
    yield f.approve(SOURCE, 1000, 100)
    yield f.transfer_from(SOURCE, OTHER, 984, result=failure("Contract", 10))
    yield f.allowance(SOURCE, 1000)
    yield f.balance(SOURCE, 983)
    yield f.transfer_from(SOURCE, OTHER, -1, result=failure("Contract", 8))
    yield f.transfer_from(SOURCE, OTHER, 0, spender=OTHER, result=DENIED)
    yield f.burn(SOURCE, 1, result=failure("Contract", 2))
    yield f.burn(SOURCE, 1, delegated=True, result=failure("Contract", 2))
    yield f.clawback(SOURCE, 1, result=failure("Contract", 2), signed=False)
    yield f.call("trust", [SOURCE], failure("Contract", 2))
    yield f.call("trust", [SELF])


def credit_cases(f):
    yield f.approve(SOURCE, 50, 100)
    yield f.burn(SOURCE, 7, delegated=True)
    yield f.allowance(SOURCE, 43)
    yield f.burn(SOURCE, 9, signed=True)
    yield f.burn(SOURCE, 1, result=DENIED)
    yield f.burn(ISSUER, 1, result=failure("Contract", 2))
    yield f.burn(ISSUER, 1, delegated=True, result=failure("Contract", 2))
    yield f.balance(SOURCE, 484)
    yield f.transfer_from(SOURCE, OTHER, 19)
    yield f.transfer_from(SOURCE, OTHER, 2, result=failure("Contract", 10))
    yield f.allowance(SOURCE, 24)
    yield f.balance(SOURCE, 465)
    yield f.balance(OTHER, 219)
    yield f.clawback(SOURCE, 0, result=failure("Contract", 10), signed=False)
    yield f.clawback(SELF, 0, result=failure("Contract", 10), signed=False)
    yield f.authorize(OTHER, False, result=DENIED, signed=False)
    yield f.call("trust", [SOURCE])
    yield f.call("trust", [ISSUER], failure("Contract", 2))
    yield f.call("trust", [ABSENT], DENIED)


def admin_cases(f):
    yield f.admin(ISSUER)
    yield f.mint(SOURCE, -1, result=failure("Contract", 8), signed=False)
    yield f.mint(SOURCE, 1, result=DENIED, signed=False)
    yield f.mint(ISSUER, 1, result=failure("Contract", 2), signed=False)
    yield f.mint(SOURCE, 10)
    yield f.balance(SOURCE, 510)
    yield f.mint(SELF, 19)
    yield f.authorize(SELF, False)
    yield f.authorized(SELF, False)
    yield f.call("transfer", [SELF, OTHER, quantity(1)], failure("Contract", 11))
    yield f.clawback(SELF, 4)
    yield f.balance(SELF, 15)
    yield f.authorized(SELF, False)
    yield f.authorize(OTHER, False)
    yield f.authorized(OTHER, False)
    yield f.clawback(OTHER, 5)
    yield f.balance(OTHER, 195)
    yield f.mint(OTHER, 1, result=failure("Contract", 11))
    yield f.authorize(OTHER, True)
    yield f.mint(OTHER, 1)
    yield f.balance(OTHER, 196)
    yield f.clawback(ISSUER, 1, result=failure("Contract", 2), signed=False)
    yield f.clawback(ACCOUNT, 1)
    yield f.balance(ACCOUNT, 4)
    yield f.set_admin(ISSUER, SELF, result=DENIED, signed=False)
    yield f.set_admin(ISSUER, SELF)
    yield f.admin(SELF)
    yield f.authorize(SELF, True, signed=False)
    yield f.mint(SELF, 10, signed=False)
    yield f.balance(SELF, 25)
    yield f.set_admin(SELF, OTHER, signed=False)
    yield f.admin(OTHER)
    yield f.mint(SELF, 1, result=DENIED)
    yield f.balance(SELF, 25)


def trust_cases(f):
    yield f.allowance(OTHER, 0)
    yield f.transfer_from(OTHER, SELF, 1, result=failure("Contract", 9))
    yield f.approve(SOURCE, 15, 9, result=failure("Contract", 9))
    yield f.approve(SOURCE, 15, 10)
    yield f.allowance(SOURCE, 15)
    yield f.approve(SOURCE, 0, 0)
    yield f.allowance(SOURCE, 0)
    yield f.call("balance", [SOURCE], failure("Contract", 13))
    yield f.call("trust", [SOURCE], DENIED)
    yield f.call("trust", [SOURCE], signed=True)
    yield f.balance(SOURCE, 0)
    yield f.authorized(SOURCE, True)
    yield f.call("trust", [SOURCE])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, required=True, help="compiled caller.wat")
    parser.add_argument("--oracle", type=Path, required=True, help="soroban-host-oracle binary")
    parser.add_argument("--lean", type=Path, help="soroban-vm binary")
    args = parser.parse_args()

    inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
    pinned = {key: inventory[key] for key in ("protocol", "host_revision")}
    try:
        version = run_json(args.oracle, "--version")
        if version != pinned:
            raise ValueError(f"oracle provenance differs from the pinned host: {version!r}")
        count = 0
        for mode, cases in (
            ("native", native_cases), ("credit", credit_cases),
            ("credit-admin", admin_cases), ("credit-trust", trust_cases),
        ):
            vectors = list(cases(Fixture(mode)))
            for runner in (args.oracle, args.lean):
                if runner is not None:
                    check_cases(runner, args.wasm, mode, vectors)
            count += len(vectors)
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        detail = (error.stderr or error.stdout) if isinstance(error, subprocess.CalledProcessError) else str(error)
        parser.exit(1, f"{detail or error}\n")
    prefix = "Lean and the pinned host" if args.lean is not None else "The pinned host"
    print(f"{prefix} matched {count} extended SAC fixture invocations")


if __name__ == "__main__":
    main()
