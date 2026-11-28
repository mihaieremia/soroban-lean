#!/usr/bin/env python3
"""Compare guest ScVal XDR and strings with the pinned Protocol 30 host."""

import argparse
import json
from pathlib import Path
import subprocess

from test_int256 import Call, check_result, ok
from test_map_abi import expected, map_val
from test_vector_abi import vec
from test_vm import MAX_U64, ROOT, run_json


BUFFER_IMPORTS = {
    "host:serialize_to_bytes", "host:deserialize_from_bytes",
    "host:string_copy_to_linear_memory", "host:string_new_from_linear_memory",
    "host:string_len", "host:fail_with_error",
}

FIXED_TYPES = {
    "u32": (3, 4), "i32": (4, 4),
    "u64": (5, 8), "i64": (6, 8),
    "timepoint": (7, 8), "duration": (8, 8),
    "u128": (9, 16), "i128": (10, 16),
    "u256": (11, 32), "i256": (12, 32),
}


def words(*values):
    return b"".join(value.to_bytes(4, "big") for value in values)


def opaque(data):
    return words(len(data)) + data + bytes(-len(data) % 4)


def value_xdr(arg):
    """Build reference XDR directly from the fixed test vectors and RFC 4506."""
    kind, value = arg.split(":", 1)
    if kind in FIXED_TYPES:
        tag, width = FIXED_TYPES[kind]
        if width == 32:
            return words(tag) + bytes.fromhex(value)
        return words(tag) + int(value).to_bytes(width, "big", signed=kind.startswith("i"))
    if kind == "bool":
        return words(0, int(value == "true"))
    if kind == "void":
        return words(1)
    if kind == "error":
        return words(2, *(int(field) for field in value.split("/")))
    if kind in ("bytes", "string", "symbol"):
        tag = {"bytes": 13, "string": 14, "symbol": 15}[kind]
        data = value.encode("ascii") if kind == "symbol" else bytes.fromhex(value)
        return words(tag) + opaque(data)
    if kind == "vec":
        items = json.loads(value)
        return words(16, 1, len(items)) + b"".join(value_xdr(item) for item in items)
    if kind == "map":
        pairs = json.loads(value)
        return words(17, 1, len(pairs)) + b"".join(
            value_xdr(key) + value_xdr(item) for key, item in pairs
        )
    if kind == "address":
        return words(18, 0, 0) + bytes.fromhex(value)
    if kind == "contract-address":
        return words(18, 1) + bytes.fromhex(value)
    raise ValueError(f"no reference XDR encoding for {kind}")


def decode_case(label, data, result):
    return Call(label, "decode", (f"bytes:{data.hex()}",), result)


def encoding_cases():
    scalars = (
        "void:", "bool:false", "bool:true",
        "u32:0", "u32:4294967295", "i32:-2147483648", "i32:-1", "i32:2147483647",
        "u64:0", f"u64:{(1 << 56) - 1}", f"u64:{1 << 56}", f"u64:{MAX_U64}",
        f"i64:{-(1 << 63)}", "i64:-1", f"i64:{(1 << 63) - 1}",
        f"timepoint:{MAX_U64}", f"duration:{MAX_U64}",
        f"u128:{(1 << 128) - 1}", f"i128:{-(1 << 127)}", f"i128:{(1 << 127) - 1}",
        "u256:" + "0123456789abcdef" * 4, "i256:" + "80" + "00" * 31,
        *[f"error:{kind}/3" for kind in range(10)],
        "error:0/4294967295",
    )
    opaque_values = (
        *[f"bytes:{bytes(range(length)).hex()}" for length in range(5)],
        "string:", "string:41", "string:00ff80", "string:c3a9f09f9982",
        "symbol:", "symbol:Ab0_", "symbol:ABCDEFGHI", "symbol:ABCDEFGHIJ",
        "symbol:abcdefghijklmnopqrstuvwxyz012345",
    )
    nested = (
        vec(), map_val(),
        vec("bool:true", "i32:-7", "error:0/1", "symbol:long_symbol_name", "string:ff"),
        map_val(("u32:3", "i32:-3"), ("symbol:key", vec("error:8/2", "bytes:0102"))),
        vec(map_val(("symbol:key", vec("void:", "i64:-1"))), vec(vec())),
        map_val(("error:0/2", "u64:1"), ("error:0/4294967295", "void:"),
                ("error:8/2", "bytes:abcd"), ("u32:1", "bool:false"),
                ("i32:-2", "i32:3"), ("i32:1", "symbol:key")),
        map_val(("symbol:a", map_val(("symbol:a", "string:ff"))),
                ("symbol:z", vec("u64:1", vec()))),
    )
    for arg in (*scalars, *opaque_values, *nested):
        encoded = value_xdr(arg)
        yield Call(f"serialize {arg}", "encode", (arg,), ok("bytes", encoded.hex()))
        if arg.startswith("error:"):
            # Returning an Error from a contract can signal failure. A successful
            # re-encoding observes its payload while keeping the result a Bytes.
            yield Call(f"deserialize {arg}", "reencode", (f"bytes:{encoded.hex()}",),
                       ok("bytes", encoded.hex()))
        else:
            yield decode_case(f"deserialize {arg}", encoded, expected(arg))

    ids = bytes(range(32)).hex()
    for arg in (f"address:{ids}", f"contract-address:{ids}",
                vec(f"address:{ids}", f"contract-address:{ids}")):
        encoded = value_xdr(arg)
        yield decode_case(f"deserialize {arg}", encoded, expected(arg))
        yield Call(f"reserialize {arg}", "reencode", (f"bytes:{encoded.hex()}",),
                   ok("bytes", encoded.hex()))


def error(kind, code):
    return {"status": "error", "kind": kind, "code": code}


def bad_xdr_cases():
    invalid_xdr = error("Value", "InvalidInput")
    unrepresentable = error("Value", "UnexpectedType")
    read_limit = error("Context", "ExceededLimit")
    for label, data in (
        ("unknown discriminant", words(23)),
        ("trailing word after Void", words(1, 0)),
        ("bad Error discriminant", words(2, 10, 0)),
        ("bad Error code", words(2, 8, 10)),
        ("invalid optional-vector discriminant", words(16, 2)),
        ("nonzero opaque padding", words(14, 1) + b"a\0\0\1"),
        ("oversized Symbol", words(15) + opaque(b"a" * 33)),
        ("unknown address discriminant", words(18, 6)),
        ("invalid account public-key discriminant", words(18, 0, 1) + bytes(32)),
    ):
        yield decode_case(label, data, invalid_xdr)

    # The host caps XDR reading at the object length, so a short field
    # exhausts the reader's byte limit before any partial field is accepted.
    for label, data in (
        ("empty", b""),
        ("truncated discriminant", b"\0\0\0"),
        ("truncated u64", words(5, 0)),
        ("truncated vector", words(16, 1, 2, 1)),
        ("truncated map pair", words(17, 1, 1, 1)),
        ("short bytes body", words(13, 4) + b"a"),
        ("short opaque padding", words(13, 1) + b"a"),
        ("truncated contract address", words(18, 1) + bytes(31)),
    ):
        yield decode_case(label, data, read_limit)

    # The pinned Rust Bool decoder recognizes true only when the word is 1.
    for word in (2, 0xFFFFFFFF):
        data = words(0, word)
        yield decode_case(f"noncanonical Bool {word}", data, ok("bool", "false"))
        yield Call(f"canonicalize Bool {word}", "reencode", (f"bytes:{data.hex()}",),
                   ok("bytes", words(0, 0).hex()))

    for label, data in (
        ("absent vector", words(16, 0)),
        ("absent map", words(17, 0)),
        ("absent map nested in a vector", words(16, 1, 1, 17, 0)),
        ("ledger-only instance key", words(20)),
        ("ledger-only nonce key", words(21, 0, 4)),
        ("ledger-only contract instance", words(19, 1, 0)),
    ):
        yield decode_case(label, data, unrepresentable)

    yield decode_case("invalid Symbol alphabet", words(15) + opaque(b"a!"), invalid_xdr)
    for label, arg in (
        ("descending map keys", map_val(("u32:3", "void:"), ("u32:1", "void:"))),
        ("duplicate nested map keys", vec(map_val(("u32:3", "void:"), ("u32:3", "void:")))),
    ):
        yield decode_case(label, value_xdr(arg), error("Object", "InvalidInput"))


def string_cases():
    greeting = "Soroban XDR".encode()
    yield Call("SDK converts a literal string", "greeting", (), ok("string", greeting.hex()))
    for blob in (b"", b"abc", b"\x00a\xff\x80", "A€🙂".encode(), bytes(range(16))):
        yield Call(f"string length in bytes {blob.hex()}", "string_length",
                   (f"string:{blob.hex()}",), ok("u32", len(blob)))
        yield Call(f"string construction preserves bytes {blob.hex()}", "string_from_bytes",
                   (f"bytes:{blob.hex()}",), ok("string", blob.hex()))
    for start, count in ((0, 4), (1, 2), (3, 1), (4, 0)):
        source = b"a\x00\xffb"
        buffer = b"Z" + source[start:start + count] + b"Z" * (7 - count)
        yield Call(f"copy offset {start}, count {count}", "copy_string_slice",
                   (f"string:{source.hex()}", f"u32:{start}", f"u32:{count}"),
                   ok("bytes", buffer.hex()))
    yield Call("copy beyond string length", "copy_string_slice",
               ("string:6162", "u32:1", "u32:2"), error("Object", "IndexBounds"))


def contract_error_cases():
    for code in (0, 7, 4294967295):
        yield Call(f"raise contract error {code}", "fail", (f"error:0/{code}",),
                   error("Contract", code))
    for kind in (1, 3, 8, 9):
        yield Call(f"reject system error type {kind}", "fail", (f"error:{kind}/3",),
                   error("Context", "UnexpectedType"))


def check_fixture_imports(binary, wasm, inventory):
    required = {tuple(item["import"]): item["id"] for item in inventory["targets"]
                if item["id"] in BUFFER_IMPORTS and item["eligible"]}
    inspected = run_json(binary, "--inspect", wasm.resolve())
    actual = {(entry["module"], entry["field"]) for entry in inspected["imports"]}
    missing = sorted(required.keys() - actual)
    if missing:
        names = ", ".join(f"{required[key]} ({':'.join(key)})" for key in missing)
        raise ValueError(f"fixture is missing required host imports: {names}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, required=True)
    parser.add_argument("--oracle", type=Path, required=True)
    parser.add_argument("--lean", type=Path, required=True)
    args = parser.parse_args()
    inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
    pinned = {key: inventory[key] for key in ("protocol", "host_revision")}
    try:
        version = run_json(args.oracle, "--version")
        if version != pinned:
            raise ValueError(f"oracle provenance differs from the pinned host: {version!r}")
        check_fixture_imports(args.lean, args.wasm, inventory)
    except (OSError, subprocess.SubprocessError, ValueError) as failure:
        parser.exit(1, f"fixture setup failed: {failure}\n")

    cases = (*encoding_cases(), *bad_xdr_cases(), *string_cases(), *contract_error_cases())
    for case in cases:
        try:
            for runner in (args.oracle, args.lean):
                check_result(runner, args.wasm, case)
        except (OSError, subprocess.SubprocessError, ValueError) as failure:
            detail = failure.stderr if isinstance(failure, subprocess.CalledProcessError) else str(failure)
            parser.exit(1, f"{case.label}: {detail or failure}\n")
    print(f"Lean and the pinned host matched {len(cases)} SDK ScVal XDR, string, and error cases")


if __name__ == "__main__":
    main()
