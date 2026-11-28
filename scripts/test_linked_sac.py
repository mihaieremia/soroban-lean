#!/usr/bin/env python3
"""Compare Wasm calls to native Stellar Asset Contracts on the pinned host and Lean."""

import argparse
from base64 import b32encode
from binascii import crc_hqx
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess

from test_linked_contracts import CALLER, failure, success, val
from test_vm import ROOT, run_json


SOURCE = "address:source"
OTHER = "address:other"
ISSUER = "issuer"
SELF = "self"
ACCOUNT = "address:" + "04" * 32
ABSENT = "address:" + "05" * 32
VOID = success(val("void", ""))
DENIED = failure("Auth", "InvalidAction")


def asset_signature(mode):
    if mode == "native":
        name, symbol, xdr = b"native", b"native", struct.pack(">I", 0)
    else:
        symbol = b"DEMO"
        issuer = bytes([3]) * 32
        payload = bytes([48]) + issuer
        strkey = b32encode(payload + crc_hqx(payload, 0).to_bytes(2, "little"))
        name = symbol + b":" + strkey
        xdr = struct.pack(">I4sI32s", 1, symbol, 0, issuer)
    # ENVELOPE_TYPE_CONTRACT_ID, network ID, CONTRACT_ID_PREIMAGE_FROM_ASSET.
    preimage = struct.pack(">I32sI", 8, bytes(32), 1) + xdr
    return sha256(preimage).hexdigest(), name.hex(), symbol.hex()


def address_value(wire):
    if wire == SELF:
        return val("contract-address", CALLER)
    aliases = {SOURCE: "01" * 32, OTHER: "02" * 32, ISSUER: "03" * 32}
    kind, _, body = wire.partition(":")
    if kind == "muxed-contract":
        return val("contract-address", body.split(":")[0])
    default = body.split(":")[0]
    return val("address", aliases.get(wire, default))


def node(target, function, args, children=()):
    return {"target": target, "function": function, "args": args, "children": list(children)}


def cases(mode):
    asset_id, name, symbol = asset_signature(mode)

    def step(export, args, result, grants=(), events=()):
        auth = json.dumps(list(grants), separators=(",", ":")) + "@" if grants else ""
        return f"{export}@{auth}{','.join(args)}", {"result": result, "events": list(events)}

    def event(from_, to, amount):
        sender, receiver = address_value(from_), address_value(to)
        payload = val("i128", str(amount))
        if to.startswith("muxed-"):
            payload = val("map", [
                [val("symbol", "amount"), payload],
                [val("symbol", "to_muxed_id"), val("u64", to.split(":")[-1])],
            ])
        if to == ISSUER and from_ != ISSUER:
            topics = [val("symbol", "burn"), sender]
        else:
            topics = [val("symbol", "transfer"), sender, receiver]
        return {"type": "contract", "contract_id": asset_id,
                "topics": [*topics, val("string", name)], "data": payload}

    def transfer(from_, to, amount, result=VOID, *, grant=True, export="transfer", wrong_amount=None):
        values = [from_, to, f"i128:{amount}"]
        grant_amount = amount if wrong_amount is None else wrong_amount
        child = node("asset", "transfer", [from_, to, f"i128:{grant_amount}"])
        grants = []
        if grant and from_ == SOURCE:
            grants = [node("self", "pay", ["asset", *values], [child])] if export == "pay" else [child]
        events = [event(from_, to, amount)] if result == VOID else []
        return step(export, ["asset", *values], result, grants, events)

    def balance(who, amount):
        return step("balance", ["asset", who], success(val("i128", str(amount))))

    def balances(source, other, self_balance):
        yield balance(SOURCE, source)
        yield balance(OTHER, other)
        yield balance(SELF, self_balance)

    def auth(who, allowed):
        return step("authorized", ["asset", who], success(val("bool", str(allowed).lower())))

    yield step("name", ["asset"], success(val("string", name)))
    yield step("symbol", ["asset"], success(val("string", symbol)))
    yield step("decimals", ["asset"], success(val("u32", "7")))
    yield step("admin", ["asset"],
               success(address_value(ISSUER)) if mode == "credit" else failure("Storage", "MissingValue"))
    yield step("init_again", ["asset", "bytes:00"], failure("Contract", 3))
    yield auth(SOURCE, True)
    yield auth(ACCOUNT, mode == "native")
    yield auth(SELF, True)
    yield transfer(SOURCE, SELF, -1, failure("Contract", 8), grant=False)
    yield transfer(SOURCE, SELF, 1, DENIED, grant=False)
    yield transfer(SOURCE, SELF, 1, DENIED, export="pay", wrong_amount=2)
    if mode == "native":
        yield from balances(1000, 200, 0)
        yield step("balance", ["asset", ACCOUNT], failure("Contract", 6))
        yield transfer(SOURCE, SELF, 30, export="pay")
        yield transfer(SELF, OTHER, 7)
        yield from balances(970, 207, 23)
        yield transfer(SOURCE, SELF, 5, failure("Contract", 43), export="abort")
        yield transfer(SOURCE, SOURCE, 1)
        yield transfer(SELF, SELF, 0)
        yield transfer(SELF, OTHER, 24, failure("Contract", 10))
        yield transfer(SOURCE, ACCOUNT, 19, failure("Contract", 14))
        yield from balances(970, 207, 23)
        yield step("balance", ["asset", ACCOUNT], failure("Contract", 6))
        yield transfer(SOURCE, ACCOUNT, 20)
        yield balance(ACCOUNT, 20)
        yield transfer(SOURCE, ABSENT, 0, failure("Contract", 6))
        yield transfer(SOURCE, OTHER, 1 << 63, failure("Contract", 12))
        yield transfer(SOURCE, "muxed-account:" + "02" * 32 + ":37", 3)
        yield transfer(SOURCE, f"muxed-contract:{CALLER}:44", 2)
        yield from balances(945, 210, 25)
        yield transfer(SOURCE, OTHER, 925)
        yield transfer(SOURCE, OTHER, 1, failure("Contract", 10))
        yield from balances(20, 1135, 25)
    else:
        yield from balances(500, 200, 0)
        yield balance(ISSUER, (1 << 63) - 1)
        yield balance(ACCOUNT, 5)
        yield step("balance", ["asset", ABSENT], failure("Contract", 13))
        yield transfer(SOURCE, SELF, 25, export="pay")
        yield transfer(SELF, OTHER, 20)
        yield transfer(SELF, OTHER, 1, failure("Contract", 10))
        yield transfer(SOURCE, ACCOUNT, 1, failure("Contract", 11))
        yield transfer(SOURCE, ABSENT, 1, failure("Contract", 13))
        yield from balances(475, 220, 5)
        yield transfer(SOURCE, ISSUER, 10)
        yield transfer(SOURCE, SELF, 0)
        yield from balances(465, 220, 5)
        yield balance(ISSUER, (1 << 63) - 1)
        yield balance(ACCOUNT, 5)


def check_cases(runner, wasm, mode, vectors):
    command = [str(runner.resolve()), "--linked-sac", str(wasm.resolve()), mode,
               *(step for step, _ in vectors)]
    completed = subprocess.run(command, capture_output=True, check=True, text=True, timeout=30)
    actual = json.loads(completed.stdout)
    if not isinstance(actual, list) or len(actual) != len(vectors):
        raise ValueError(f"{runner} {mode}: expected {len(vectors)} results, got {actual!r}")
    for (step, expected), observed in zip(vectors, actual, strict=True):
        if expected != observed:
            raise ValueError(f"{runner} {mode} {step}: expected {expected!r}, got {observed!r}")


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
        for mode in ("native", "credit"):
            vectors = list(cases(mode))
            for runner in (args.oracle, args.lean):
                if runner is not None:
                    check_cases(runner, args.wasm, mode, vectors)
            count += len(vectors)
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        detail = (error.stderr or error.stdout) if isinstance(error, subprocess.CalledProcessError) else str(error)
        parser.exit(1, f"{detail or error}\n")
    prefix = "Lean and the pinned host" if args.lean is not None else "The pinned host"
    print(f"{prefix} matched {count} linked SAC fixture invocations")


if __name__ == "__main__":
    main()
