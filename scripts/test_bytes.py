#!/usr/bin/env python3
"""Compare SDK byte-buffer operations on the pinned host and Lean."""

import argparse
import json
from pathlib import Path
import subprocess

from test_int256 import Call, check_result, ok, typed
from test_vm import ROOT, run_json


INDEX_BOUNDS = {"status": "error", "kind": "Object", "code": "IndexBounds"}
INVALID_RANGE = {"status": "error", "kind": "Object", "code": "InvalidInput"}
POSITION_OVERFLOW = {"status": "error", "kind": "Value", "code": "ArithDomain"}


def cases():
    empty = typed("bytes", "")
    data = typed("bytes", "102030")
    arbitrary = typed("bytes", "00ff80")
    zero = typed("u32", 0)
    one = typed("u32", 1)
    two = typed("u32", 2)
    three = typed("u32", 3)
    four = typed("u32", 4)
    five = typed("u32", 5)
    ff = typed("u32", 255)
    yield Call("empty allocation", "empty", (), ok("bytes", ""))
    yield Call("new from linear memory", "from_mem", (), ok("bytes", "0080ff"))
    yield Call("copy to linear memory", "copy_to_mem", (arbitrary,), ok("bytes", "00ff80"))
    yield Call("overwrite from linear memory", "copy_from_mem", (data, one), ok("bytes", "10abcd"))
    yield Call("extend from linear memory", "copy_from_mem", (data, two), ok("bytes", "1020abcd"))
    yield Call("append from linear memory", "copy_from_mem", (data, three), ok("bytes", "102030abcd"))
    yield Call("zero-fill gap before copy", "copy_from_mem", (data, five), ok("bytes", "1020300000abcd"))
    yield Call("copy preserves original handle", "copy_from_and_original", (data, five),
               ok("bytes", "1020300000abcd102030"))
    yield Call("object copy range overflows u32", "copy_from_mem",
               (data, typed("u32", (1 << 32) - 1)), POSITION_OVERFLOW)
    yield Call("replace a byte", "put", (data, one, ff), ok("bytes", "10ff30"))
    yield Call("put preserves original handle", "put_and_original", (data, one, ff),
               ok("bytes", "10ff30102030"))
    yield Call("put at length", "put", (data, three, ff), INDEX_BOUNDS)
    yield Call("get a byte", "get", (arbitrary, one), ok("u32", 255))
    yield Call("get at length", "get", (data, three), INDEX_BOUNDS)
    yield Call("delete a byte", "del", (data, one), ok("bytes", "1030"))
    yield Call("delete at length", "del", (data, three), INDEX_BOUNDS)
    yield Call("nonempty length", "len", (data,), ok("u32", 3))
    yield Call("empty length", "len", (empty,), ok("u32", 0))
    yield Call("push into empty", "push", (empty, ff), ok("bytes", "ff"))
    yield Call("push a zero byte", "push", (data, zero), ok("bytes", "10203000"))
    yield Call("pop last byte", "pop", (data,), ok("bytes", "1020"))
    yield Call("pop a single byte", "pop", (typed("bytes", "ff"),), ok("bytes", ""))
    yield Call("pop from empty", "pop", (empty,), INDEX_BOUNDS)
    yield Call("front byte", "front", (arbitrary,), ok("u32", 0))
    yield Call("front of empty", "front", (empty,), INDEX_BOUNDS)
    yield Call("back byte", "back", (arbitrary,), ok("u32", 128))
    yield Call("back of empty", "back", (empty,), INDEX_BOUNDS)
    yield Call("insert in middle", "insert", (data, one, ff), ok("bytes", "10ff2030"))
    yield Call("insert at length", "insert", (data, three, ff), ok("bytes", "102030ff"))
    yield Call("insert beyond length", "insert", (data, four, ff), INDEX_BOUNDS)
    yield Call("append bytes", "append", (data, arbitrary), ok("bytes", "10203000ff80"))
    yield Call("append empty suffix", "append", (data, empty), ok("bytes", "102030"))
    yield Call("slice a subrange", "slice", (data, one, three), ok("bytes", "2030"))
    yield Call("empty slice at length", "slice", (data, three, three), ok("bytes", ""))
    yield Call("reverse in-bounds range", "slice", (data, two, one), INVALID_RANGE)
    yield Call("reverse range beyond length", "slice", (data, four, one), INDEX_BOUNDS)
    yield Call("slice end beyond length", "slice", (data, zero, four), INDEX_BOUNDS)
    yield Call("convert bytes to string", "to_string", (arbitrary,), ok("string", "00ff80"))
    yield Call("convert empty bytes to string", "to_string", (empty,), ok("string", ""))
    yield Call("round-trip bytes through string", "string_roundtrip", (arbitrary,),
               ok("bytes", "00ff80"))


def check_fixture_imports(binary, wasm, inventory):
    required = {
        tuple(target["import"]): target["id"]
        for target in inventory["targets"]
        if target["eligible"] and (
            target["id"].startswith("host:bytes_") or target["id"] == "host:string_to_bytes"
        )
    }
    inspected = run_json(binary, "--inspect", wasm.resolve())
    actual = {(entry["module"], entry["field"]) for entry in inspected["imports"]}
    missing = sorted(required.keys() - actual)
    if missing:
        names = ", ".join(required[key] for key in missing)
        raise ValueError(f"fixture is missing required host imports: {names}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, required=True, help="compiled byte-buffer fixture")
    parser.add_argument("--oracle", type=Path, required=True, help="soroban-host-oracle binary")
    parser.add_argument("--lean", type=Path, required=True, help="soroban-vm binary")
    args = parser.parse_args()
    inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
    expected_version = {key: inventory[key] for key in ("protocol", "host_revision")}
    try:
        version = run_json(args.oracle, "--version")
        if version != expected_version:
            raise ValueError(f"oracle provenance differs from the pinned host: {version!r}")
        check_fixture_imports(args.lean, args.wasm, inventory)
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        parser.exit(1, f"fixture setup failed: {error}\n")

    vectors = list(cases())
    for case in vectors:
        try:
            for runner in (args.oracle, args.lean):
                check_result(runner, args.wasm, case)
        except (OSError, subprocess.SubprocessError, ValueError) as error:
            detail = error.stderr if isinstance(error, subprocess.CalledProcessError) else str(error)
            parser.exit(1, f"{case.label}: {detail or error}\n")
    print(f"Lean and the pinned host matched {len(vectors)} SDK byte-buffer cases")


if __name__ == "__main__":
    main()
