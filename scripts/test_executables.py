#!/usr/bin/env python3
"""Compare executable values and ledger lookups with the pinned Protocol 30 host."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from test_int256 import VOID, ok
from test_vm import ROOT, run_json


def error(kind, code):
    return {"status": "error", "kind": kind, "code": code}


def value(kind, data):
    return {"type": kind, "value": data}


def cases(wasm_hash, reference_hash):
    def call(export, expected, *args):
        return f"{export}@{','.join(args)}", expected

    def vector(*values):
        return {"status": "ok", **value("vec", list(values))}

    def opaque(discriminant, data):
        return (
            discriminant.to_bytes(4, "big")
            + len(data).to_bytes(4, "big")
            + data
            + bytes(-len(data) % 4)
        )

    wasm = vector(value("symbol", "Wasm"), value("bytes", wasm_hash))
    zero = bytes(32).hex()
    invalid = error("Value", "InvalidInput")
    missing = error("Storage", "MissingValue")
    invalid_store = error("Storage", "InvalidInput")
    invalid_delete = error("Storage", "InvalidAction")
    valid_hash = f"bytes:{wasm_hash}"
    tag_a = "executable-tag:61"

    yield call("current", wasm)
    yield call("lookup", wasm, "self")
    yield call("lookup", vector(value("symbol", "Wasm"), value("bytes", reference_hash)), "reference")
    external_tag = f"executable-tag:{b'external'.hex()}"
    yield call("get", ok("bytes", reference_hash), external_tag, "u32:1")
    yield call("put", VOID, external_tag, valid_hash, "u32:1")
    yield call("lookup", wasm, "reference")
    yield call("get", ok("bytes", wasm_hash), external_tag, "u32:1")
    yield call("lookup", vector(value("symbol", "Account")), "account")
    yield call("lookup", vector(value("symbol", "StellarAsset")), "sac")
    for kind in ("address", "contract-address"):
        yield call("lookup", VOID, f"{kind}:{zero}")
    for invalid_input in ("u32:0", f"muxed-account:{zero}:1", f"muxed-contract:{zero}:1"):
        yield call("lookup", invalid, invalid_input)
    for invalid_input in ("u32:0", "bytes:61", tag_a):
        yield call("tag", invalid, invalid_input)

    for data in (b"", b"a", b"a\x00\xff", b"\x00\x80\xfe\xff", bytes(range(256))):
        tag = data.hex()
        tag_xdr = opaque(22, data).hex()
        yield call("tag", ok("executable-tag", tag), f"string:{tag}")
        yield call("encode", ok("bytes", tag_xdr), f"executable-tag:{tag}")
        yield call("decode", ok("executable-tag", tag), f"bytes:{tag_xdr}")

    tag_bytes = b"a\x00\xff"
    tag = value("executable-tag", tag_bytes.hex())
    string = value("string", tag_bytes.hex())
    yield call("nest", vector(tag, value("vec", [string, tag])),
               "executable-tag:6100ff", "string:6100ff")
    nested_xdr = bytes.fromhex("000000100000000100000002")
    nested_xdr += opaque(22, tag_bytes) + opaque(14, tag_bytes)
    yield call("decode", vector(tag, string), f"bytes:{nested_xdr.hex()}")
    tag_xdr = opaque(22, tag_bytes).hex()
    yield call("decode", error("Context", "ExceededLimit"), f"bytes:{tag_xdr[:-2]}")
    yield call("decode", invalid, f"bytes:{tag_xdr[:-2]}01")
    yield call("decode", invalid, f"bytes:{tag_xdr}00")

    for export in ("compare", "nested_cmp"):
        for left, right, order in (
            (tag_a, "executable-tag:6100", -1),
            (tag_a, "executable-tag:61", 0),
            ("executable-tag:ff", "executable-tag:00", 1),
            ("string:61", tag_a, -1),
            ("symbol:a", tag_a, -1),
        ):
            yield call(export, ok("i64", order), left, right)

    for mode in ("u32:0", "u32:1", "u32:2"):
        yield call("has", ok("bool", "false"), tag_a, mode)
        yield call("get", missing, tag_a, mode)
        yield call("del", invalid_delete, tag_a, mode)
    for mode in ("u32:0", "u32:2"):
        yield call("put", invalid_store, tag_a, valid_hash, mode)
    yield call("put", invalid_store, tag_a, "u32:5", "u32:1")
    yield call("put", error("Object", "UnexpectedSize"), tag_a, "bytes:6100", "u32:1")
    yield call("put", missing, tag_a, f"bytes:{zero}", "u32:1")
    yield call("put", VOID, tag_a, valid_hash, "u32:1")
    yield call("has", ok("bool", "true"), tag_a, "u32:1")
    yield call("get", ok("bytes", wasm_hash), tag_a, "u32:1")
    for mode in ("u32:0", "u32:1", "u32:2"):
        yield call("del", invalid_delete, tag_a, mode)
        yield call("put", VOID, "string:61", "u32:5", mode)
        yield call("get", ok("u32", 5), "string:61", mode)
    yield call("get", ok("bytes", wasm_hash), tag_a, "u32:1")


def check(runner, wasm, vectors):
    run = subprocess.run(
        [str(runner.resolve()), "--executables", str(wasm.resolve()), *(step for step, _ in vectors)],
        capture_output=True, check=True, text=True, timeout=30,
    )
    result = json.loads(run.stdout)
    if not isinstance(result, list):
        raise ValueError(f"{runner.name} did not return a JSON array")
    if len(result) != len(vectors):
        raise ValueError(f"{runner.name} returned {len(result)} results for {len(vectors)} calls")
    for (step, expected), observed in zip(vectors, result):
        if observed != expected:
            raise ValueError(f"{runner.name}: {step} expected {expected!r}, got {observed!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, required=True)
    parser.add_argument("--oracle", type=Path, required=True)
    parser.add_argument("--lean", type=Path)
    args = parser.parse_args()
    inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
    pinned = {key: inventory[key] for key in ("protocol", "host_revision")}
    try:
        if run_json(args.oracle, "--version") != pinned:
            raise ValueError("oracle provenance differs from the pinned host")
        wasm = args.wasm.read_bytes()
        wasm_hash = sha256(wasm).hexdigest()
        reference_hash = sha256(wasm + bytes((0, 2, 1, ord("x")))).hexdigest()
        vectors = list(cases(wasm_hash, reference_hash))
        check(args.oracle, args.wasm, vectors)
        if args.lean:
            check(args.lean, args.wasm, vectors)
    except (OSError, subprocess.SubprocessError, ValueError) as exc:
        detail = exc.stderr if isinstance(exc, subprocess.CalledProcessError) else str(exc)
        parser.exit(1, f"{detail or exc}\n")
    runners = "Lean and the pinned host" if args.lean else "The pinned host"
    print(f"{runners} matched {len(vectors)} executable cases")


if __name__ == "__main__":
    main()
