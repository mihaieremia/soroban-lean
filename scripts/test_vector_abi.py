#!/usr/bin/env python3
"""Compare the Protocol 30 vector ABI and object comparison in both runners."""

import argparse
import json
from pathlib import Path
import subprocess

from test_int256 import Call, VOID, check_result, ok, typed
from test_vm import MAX_SMALL_U64, MAX_U64, ROOT, run_json


INDEX_BOUNDS = {"status": "error", "kind": "Object", "code": "IndexBounds"}
INVALID_RANGE = {"status": "error", "kind": "Object", "code": "InvalidInput"}
UNEXPECTED_SIZE = {"status": "error", "kind": "Object", "code": "UnexpectedSize"}
UNEXPECTED_TYPE = {"status": "error", "kind": "Value", "code": "UnexpectedType"}
MAX_U32 = (1 << 32) - 1


def vec(*items):
    return "vec:" + json.dumps(items, separators=(",", ":"))


def value_node(arg):
    kind, value = arg.split(":", 1)
    if kind == "vec":
        value = [value_node(item) for item in json.loads(value)]
    return {"type": kind, "value": value}


def ok_value(arg):
    return {"status": "ok", **value_node(arg)}


def vector_cases():
    a = "u32:1"
    b = f"u64:{MAX_U64}"
    c = "bytes:00ff"
    d = vec("i64:-9", "void:", "bool:false")
    empty = vec()
    pair = vec(b, d)
    values = vec(a, b, c)
    input_values = (values,)
    index = lambda n: typed("u32", n)
    yield Call("allocate empty vector", "empty", (), ok_value(empty))
    yield Call("linear-memory constructor stores object and nested vector", "pair",
               (b, d), ok_value(pair))
    yield Call("replace value with nested vector", "set", (*input_values, index(1), d),
               ok_value(vec(a, d, c)))
    yield Call("mutating an SDK clone preserves original", "set_clone", (pair, index(0), c),
               ok_value(vec(pair, vec(c, d))))
    yield Call("get returns an object", "get", (*input_values, index(1)), ok_value(b))
    yield Call("get returns nested vector", "get", (pair, index(1)), ok_value(d))
    yield Call("checked get in bounds", "get_opt", (pair, index(1)), ok_value(d))
    yield Call("checked get at length returns void", "get_opt", (pair, index(2)), VOID)
    for i, result in enumerate((vec(b, c), vec(a, c), vec(a, b))):
        yield Call(f"delete at {i}", "delete", (*input_values, index(i)), ok_value(result))
    yield Call("empty vector length", "length", (empty,), ok("u32", 0))
    yield Call("vector length", "length", input_values, ok("u32", 3))
    yield Call("prepend value", "push_front", (*input_values, d), ok_value(vec(d, a, b, c)))
    yield Call("append value", "push_back", (*input_values, d), ok_value(vec(a, b, c, d)))
    yield Call("push into empty vector", "push_back", (empty, b), ok_value(vec(b)))
    yield Call("extract and remove first", "pop_front", input_values,
               ok_value(vec(a, vec(b, c))))
    yield Call("extract and remove last", "pop_back", input_values,
               ok_value(vec(c, vec(a, b))))
    yield Call("pop singleton", "pop_back", (vec(b),), ok_value(vec(b, empty)))
    yield Call("first value", "front", input_values, ok_value(a))
    yield Call("last value", "back", input_values, ok_value(c))
    for i, result in enumerate((vec(d, a, b, c), vec(a, d, b, c), vec(a, b, d, c),
                                vec(a, b, c, d))):
        yield Call(f"insert at {i}", "insert", (*input_values, index(i), d), ok_value(result))
    yield Call("append vectors", "append", (values, pair), ok_value(vec(a, b, c, b, d)))
    yield Call("append empty vector", "append", (values, empty), ok_value(values))
    yield Call("nonempty slice uses exclusive end", "slice", (*input_values, index(1), index(3)),
               ok_value(vec(b, c)))
    yield Call("empty slice at end", "slice", (*input_values, index(3), index(3)),
               ok_value(empty))
    yield Call("unpack then read object handles and nested vector", "unpack_pair",
               (pair,), ok_value(pair))
    yield Call("unpack then read inline values", "unpack_pair", (vec(a, "bool:true"),),
               ok_value(vec(a, "bool:true")))
    yield Call("unpack requires exact length (short)", "unpack_pair", (vec(a),), UNEXPECTED_SIZE)
    yield Call("unpack requires exact length (long)", "unpack_pair", input_values, UNEXPECTED_SIZE)
    for export, alias_count in (("get_object_aliases", 2), ("unpack_object_aliases", 4)):
        expected = vec(*(["u64:1"] * alias_count), "bool:true")
        yield Call(f"{export} preserves object tags and allocates distinct aliases", export, (),
                   ok_value(expected))
    for export, args in (
        ("get", (values, index(3))),
        ("get", (values, index(MAX_U32))),
        ("set", (values, index(3), d)),
        ("delete", (values, index(3))),
        ("pop_front", (empty,)),
        ("pop_back", (empty,)),
        ("front", (empty,)),
        ("back", (empty,)),
        ("insert", (values, index(4), d)),
        ("slice", (values, index(0), index(4))),
        ("slice", (values, index(4), index(1))),
    ):
        yield Call(f"{export} out of bounds {args!r}", export, args, INDEX_BOUNDS)
    yield Call("slice with in-bounds reversed endpoints", "slice",
               (*input_values, index(2), index(1)), INVALID_RANGE)


def search_cases():
    left = vec("u32:1", "bytes:ff")
    right = vec("u32:1", "bytes:fe")
    values = vec(left, right, left, right, left)
    yield Call("deep equality first occurrence", "first_index", (values, left), ok("u32", 0))
    yield Call("deep equality last occurrence", "last_index", (values, left), ok("u32", 4))
    yield Call("deep equality distinguishes equal-length objects", "first_index",
               (values, right), ok("u32", 1))
    yield Call("first search distinguishes scalar types", "first_index",
               (vec("u32:0", "u128:0"), "u64:0"), VOID)
    yield Call("last search misses", "last_index", (values, vec("u32:1")), VOID)
    yield Call("first search in an empty vector", "first_index", (vec(), left), VOID)
    yield Call("last search in an empty vector", "last_index", (vec(), left), VOID)

    numbers = vec("i64:-72057594037927936", "i64:-1", "i64:3", "i64:3", "i64:3", "i64:9")
    for item, found, position in (
        ("i64:-72057594037927937", False, 0),
        ("i64:-72057594037927936", True, 0),
        ("i64:-1", True, 1),
        ("i64:0", False, 2),
        ("i64:3", True, 3),
        ("i64:4", False, 5),
        ("i64:10", False, 6),
    ):
        expected = ok_value(vec(f"bool:{str(found).lower()}", typed("u32", position)))
        yield Call(f"binary search signed values: {item}", "binary_search",
                   (numbers, item), expected)
    for label, sequence, item, found, position in (
        ("empty", vec(), left, False, 0),
        ("two equal values choose upper midpoint", vec(left, left), left, True, 1),
        ("recursive order", vec(right, left), left, True, 1),
        ("recursive insertion index", vec(right, left), vec("u32:1", "bytes:fe01"), False, 1),
        ("different integer types retain their order",
         vec("u64:0", "i64:-1", "u128:0"), "u64:1", False, 1),
        ("bytes use unsigned lexicographic order", vec("bytes:7f", "bytes:ff"), "bytes:80", False, 1),
    ):
        expected = ok_value(vec(f"bool:{str(found).lower()}", typed("u32", position)))
        yield Call(f"binary search {label}", "binary_search", (sequence, item), expected)


def comparison_cases():
    inner = vec("bytes:ab", "i64:-9")
    short = vec(inner)
    long = vec(inner, "u64:0")
    for label, left, right, result in (
        ("empty", vec(), vec(), 0),
        ("equal nested vectors", short, short, 0),
        ("matching prefix compares shorter first", short, long, -1),
        ("matching prefix compared in reverse", long, short, 1),
        ("bytes comparison reaches nested object", vec(vec("bytes:ff"), "u32:0"),
         vec(vec("bytes:01"), "u32:9"), 1),
        ("mixed numeric types retain their type order", vec("u64:0"), vec("u128:0"), -1),
    ):
        yield Call(f"SDK vector compare {label}", "compare_vec", (left, right), ok("i64", result))
    for label, left, right, result in (
        ("same unsigned type across object threshold",
         f"u64:{MAX_SMALL_U64 + 1}", f"u64:{MAX_SMALL_U64}", 1),
        ("same signed type across object threshold", "i64:-36028797018963969",
         "i64:-36028797018963968", -1),
        ("same type across object threshold, small first",
         f"u64:{MAX_SMALL_U64}", f"u64:{MAX_SMALL_U64 + 1}", -1),
        ("different types when left is object", vec(), "u64:0", 1),
        ("different types when right is object", "u64:0", vec(), -1),
        ("object comparison may recurse", short, long, -1),
    ):
        yield Call(f"raw object compare {label}", "compare_val", (left, right), ok("i64", result))
    yield Call("raw object compare rejects two inline inputs", "compare_val",
               ("u32:0", "u64:0"), UNEXPECTED_TYPE)


def check_fixture_imports(binary, wasm, inventory):
    required = {
        tuple(target["import"]): target["id"]
        for target in inventory["targets"]
        if target["id"] in {"host:obj_cmp", "host:obj_from_u64"} or target.get("module") == "vec"
    }
    inspected = run_json(binary, "--inspect", wasm.resolve())
    actual = {(entry["module"], entry["field"]) for entry in inspected["imports"]}
    missing = sorted(required.keys() - actual)
    if missing:
        names = ", ".join(f"{required[key]} ({':'.join(key)})" for key in missing)
        raise ValueError(f"fixture is missing required host imports: {names}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, required=True, help="compiled vector ABI fixture")
    parser.add_argument("--oracle", type=Path, required=True, help="soroban-host-oracle binary")
    parser.add_argument("--lean", type=Path, required=True, help="soroban-vm binary")
    args = parser.parse_args()
    inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
    pinned = {key: inventory[key] for key in ("protocol", "host_revision")}
    try:
        version = run_json(args.oracle, "--version")
        if version != pinned:
            raise ValueError(f"oracle provenance differs from the pinned host: {version!r}")
        check_fixture_imports(args.lean, args.wasm, inventory)
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        parser.exit(1, f"fixture setup failed: {error}\n")

    cases = (*vector_cases(), *search_cases(), *comparison_cases())
    for case in cases:
        try:
            for runner in (args.oracle, args.lean):
                check_result(runner, args.wasm, case)
        except (OSError, subprocess.SubprocessError, ValueError) as error:
            detail = error.stderr if isinstance(error, subprocess.CalledProcessError) else str(error)
            parser.exit(1, f"{case.label}: {detail or error}\n")
    print(f"Lean and the pinned host matched {len(cases)} SDK vector ABI cases")


if __name__ == "__main__":
    main()
