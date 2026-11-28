#!/usr/bin/env python3
"""Compare muxed-address behavior on Lean and the pinned Protocol 30 host."""

import argparse
import json
from pathlib import Path
import subprocess

from test_int256 import Call, VOID, check_result, ok
from test_strkey_address import strkey
from test_vm import MAX_U64, ROOT, run_json


INVALID_INPUT = {"status": "error", "kind": "Value", "code": "InvalidInput"}
UNEXPECTED_TYPE = {"status": "error", "kind": "Value", "code": "UnexpectedType"}
XDR_LIMIT = {"status": "error", "kind": "Context", "code": "ExceededLimit"}
INVALID_KEY = {"status": "error", "kind": "Storage", "code": "InvalidInput"}
MISSING_KEY = {"status": "error", "kind": "Storage", "code": "MissingValue"}

ZERO = bytes(32)
ASCENDING = bytes(range(32))
HIGH = bytes([255]) * 32
MIXED_ID = 0x0102030405060708


def scalar(kind, value):
    return {"type": kind, "value": str(value)}


def muxed(kind, address, mux_id):
    return scalar(kind, f"{address.hex()}:{mux_id}")


def typed(value):
    kind = value["type"]
    data = value["value"]
    if kind == "vec":
        data = json.dumps([typed(item) for item in data])
    if kind == "map":
        data = json.dumps([[typed(key), typed(item)] for key, item in data])
    return f"{kind}:{data}"


def result(value):
    return {"status": "ok", **value}


def strkey_cases():
    for version, kind in ((48, "address"), (16, "contract-address"),
                          (96, "muxed-account"), (176, "muxed-contract")):
        for address, mux_id in ((ZERO, 0), (ASCENDING, MIXED_ID), (HIGH, MAX_U64)):
            if version in (96, 176):
                payload = address + mux_id.to_bytes(8, "big")
                decoded = muxed(kind, address, mux_id)
            else:
                payload = address
                decoded = scalar(kind, address.hex())
            encoded = strkey(version, payload).hex()
            label = f"{kind} {mux_id}"
            for input_kind in ("string", "bytes"):
                arg = f"{input_kind}:{encoded}"
                yield Call(f"{label} from {input_kind}", "decode", (arg,), result(decoded))
                yield Call(f"{label} round trip from {input_kind}", "roundtrip", (arg,),
                           ok("string", encoded))
            yield Call(f"{label} encode", "encode", (typed(decoded),), ok("string", encoded))

    for version in (96, 176):
        canonical = strkey(version, bytes(40))
        alphabet = b"ABCDEFGHIJKLMNOPQRSTUVWXYZ234567"
        padding_alias = canonical[:-1] + bytes([alphabet[alphabet.index(canonical[-1]) + 1]])
        bad_checksum = canonical[:-3] + (b"A" if canonical[-3:-2] != b"A" else b"B") + canonical[-2:]
        invalid = (
            ("empty", b""),
            ("short", canonical[:-1]),
            ("long", canonical + b"A"),
            ("lowercase", canonical.lower()),
            ("invalid base32", canonical[:-1] + b"0"),
            ("invalid UTF-8", canonical[:-1] + b"\xff"),
            ("nonzero base32 padding bits", padding_alias),
            ("bad checksum", bad_checksum),
            ("unsupported version", strkey(24, bytes(40))),
            ("ordinary version with muxed length", strkey(16, bytes(40))),
            ("muxed version with ordinary length", strkey(version, ZERO)),
        )
        for description, text in invalid:
            for kind in ("string", "bytes"):
                yield Call(f"{chr(canonical[0])} {description} as {kind}", "decode",
                           (f"{kind}:{text.hex()}",), INVALID_INPUT)

    for export in ("decode", "encode"):
        for arg in ("u32:1", "vec:[]"):
            yield Call(f"{export} wrong argument {arg}", export, (arg,), UNEXPECTED_TYPE)


def object_cases():
    for version, discriminant, kind, base_kind in (
        (96, 2, "muxed-account", "address"),
        (176, 5, "muxed-contract", "contract-address"),
    ):
        for mux_id in (0, (1 << 56) - 1, 1 << 56, MIXED_ID, MAX_U64):
            label = f"{kind} {mux_id}"
            val = muxed(kind, ASCENDING, mux_id)
            arg = typed(val)
            xdr = f"00000012{discriminant:08x}{mux_id:016x}{ASCENDING.hex()}"
            text = strkey(version, ASCENDING + mux_id.to_bytes(8, "big")).hex()
            yield Call(f"{label} extract address", "address", (arg,), ok(base_kind, ASCENDING.hex()))
            yield Call(f"{label} extract ID", "id", (arg,), ok("u64", mux_id))
            yield Call(f"{label} serialize", "serialize", (arg,), ok("bytes", xdr))
            yield Call(f"{label} deserialize", "deserialize", (f"bytes:{xdr}",), result(val))
            yield Call(f"{label} restore for ID extraction", "restore", (f"string:{text}",),
                       ok("u64", mux_id))
        yield Call(f"{kind} truncated XDR", "deserialize", (f"bytes:{xdr[:-2]}",), XDR_LIMIT)
        yield Call(f"{kind} trailing XDR bytes", "deserialize", (f"bytes:{xdr}00",), INVALID_INPUT)

    for export in ("address", "id"):
        for arg in (f"address:{ZERO.hex()}", f"contract-address:{ZERO.hex()}", "u32:0", "bytes:"):
            yield Call(f"{export} rejects {arg}", export, (arg,), INVALID_INPUT)


def comparison_cases():
    account = muxed("muxed-account", ASCENDING, MIXED_ID)
    contract = muxed("muxed-contract", ASCENDING, MIXED_ID)
    for label, left, right, order in (
        ("same muxed account", account, account, 0),
        ("same muxed contract", contract, contract, 0),
        ("muxed account before muxed contract", account, contract, -1),
        ("ordinary account before muxed account", scalar("address", HIGH.hex()), account, -1),
        ("ordinary contract before muxed account", scalar("contract-address", HIGH.hex()), account, -1),
        ("inline scalar before muxed contract", scalar("u32", 1), contract, -1),
    ):
        yield Call(label, "compare", (typed(left), typed(right)), ok("i32", order))
    for kind in ("muxed-account", "muxed-contract"):
        left = typed(muxed(kind, HIGH, 0))
        for right, order in ((muxed(kind, ZERO, 1), -1), (muxed(kind, ZERO, 0), 1)):
            yield Call(f"{kind} orders by ID then address", "compare", (left, typed(right)),
                       ok("i32", order))


def storage_cases():
    account = muxed("muxed-account", ASCENDING, MIXED_ID)
    contract = muxed("muxed-contract", HIGH, MAX_U64)
    nested = {"type": "vec", "value": [account, {"type": "map", "value": [[contract, account]]}]}
    key_map_value = {"type": "map", "value": [[scalar("u64", 1), contract]]}
    for mode, number in (("temporary", 0), ("persistent", 1), ("instance", 2)):
        storage_type = f"u32:{number}"
        for val in (account, contract, nested, key_map_value):
            key = typed(val)
            for export, args, expected in (
                ("put", (key, "u64:1"), INVALID_KEY),
                ("has", (key,), ok("bool", "false") if number == 2 else INVALID_KEY),
                ("get", (key,), MISSING_KEY if number == 2 else INVALID_KEY),
                ("del", (key,), VOID if number == 2 else INVALID_KEY),
            ):
                yield Call(f"{mode} {export} key {key}", export, (*args, storage_type), expected)
            yield Call(f"{mode} value {key}", "store", ("u32:1", key, storage_type), result(val))
    for val in (account, contract, nested, key_map_value):
        key = typed(val)
        for export, expected in (
            ("stage_then_remove", ok("u64", 9)),
            ("stage_then_error", {"status": "error", "kind": "Contract", "code": 17}),
            ("stage_then_trap", {"status": "error", "kind": "WasmVm", "code": "InvalidAction"}),
        ):
            yield Call(f"instance {export} key {key}", export, (key, "u64:9"), expected)


def cases():
    yield from strkey_cases()
    yield from object_cases()
    yield from comparison_cases()
    account = muxed("muxed-account", ASCENDING, MIXED_ID)
    contract = muxed("muxed-contract", HIGH, MAX_U64)
    nested_map = {"type": "map", "value": [[contract, account]]}
    text = strkey(96, ASCENDING + MIXED_ID.to_bytes(8, "big")).hex()
    yield Call("nested muxed XDR restoration", "nested", (f"string:{text}", typed(nested_map)),
               result({"type": "vec", "value": [account, nested_map]}))
    yield from storage_cases()


def check_ledger_boundary(runner, wasm):
    key = typed(scalar("address", ZERO.hex()))
    value = muxed("muxed-account", ASCENDING, MAX_U64)
    sequence = (f"store@-@{key},{typed(value)},u32:1", f"@ttl@persistent@{typed(value)}")
    run = subprocess.run(
        [str(runner.resolve()), "--ledger", str(wasm.resolve()), *sequence],
        capture_output=True, check=True, text=True, timeout=30,
    )
    observed = json.loads(run.stdout)
    expected = [result(value), INVALID_KEY]
    if observed != expected:
        raise ValueError(f"{runner.name}: muxed ledger cases expected {expected!r}, got {observed!r}")
    return len(sequence)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, required=True)
    parser.add_argument("--oracle", type=Path, required=True)
    parser.add_argument("--lean", type=Path, required=True)
    args = parser.parse_args()
    inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
    pinned = {key: inventory[key] for key in ("protocol", "host_revision")}
    vectors = list(cases())
    try:
        if run_json(args.oracle, "--version") != pinned:
            raise ValueError("oracle provenance differs from the pinned host")
        imports = run_json(args.lean, "--inspect", args.wasm.resolve())["imports"]
        actual = {(entry["module"], entry["field"]) for entry in imports}
        required = {"host:get_address_from_muxed_address", "host:get_id_from_muxed_address",
                    "host:strkey_to_muxed_address", "host:muxed_address_to_strkey"}
        for target in inventory["targets"]:
            if target["id"] in required and tuple(target["import"]) not in actual:
                raise ValueError(f"fixture does not import {target['id']}")
        for case in vectors:
            for runner in (args.oracle, args.lean):
                try:
                    check_result(runner, args.wasm, case)
                except ValueError as error:
                    raise ValueError(f"{case.label}: {error}") from error
        count = len(vectors) + check_ledger_boundary(args.oracle, args.wasm)
        check_ledger_boundary(args.lean, args.wasm)
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        detail = error.stderr if isinstance(error, subprocess.CalledProcessError) else str(error)
        parser.exit(1, f"{detail or error}\n")
    print(f"Lean and the pinned host matched {count} muxed-address cases")


if __name__ == "__main__":
    main()
