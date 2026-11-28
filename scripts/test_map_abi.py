#!/usr/bin/env python3
"""Compare the Protocol 30 map and symbol ABIs against the pinned host."""

import argparse
import json
from pathlib import Path
import subprocess

from test_int256 import Call, VOID, check_result, ok
from test_vector_abi import vec
from test_vm import MAX_U64, ROOT, run_json


INDEX_BOUNDS = {"status": "error", "kind": "Object", "code": "IndexBounds"}
INVALID_KEY_ORDER = {"status": "error", "kind": "Object", "code": "InvalidInput"}
MISSING_KEY = {"status": "error", "kind": "Object", "code": "MissingValue"}
UNEXPECTED_SIZE = {"status": "error", "kind": "Object", "code": "UnexpectedSize"}
UNEXPECTED_TYPE = {"status": "error", "kind": "Value", "code": "UnexpectedType"}
INVALID_SYMBOL = {"status": "error", "kind": "Value", "code": "InvalidInput"}
MISSING_SYMBOL = {"status": "error", "kind": "Value", "code": "MissingValue"}
SYMBOL_IMPORTS = {
    "host:symbol_copy_to_linear_memory", "host:symbol_new_from_linear_memory",
    "host:symbol_len", "host:symbol_index_in_linear_memory",
}


def map_val(*entries):
    return "map:" + json.dumps(entries, separators=(",", ":"))


def node(arg):
    kind, value = arg.split(":", 1)
    if kind == "vec":
        value = [node(item) for item in json.loads(value)]
    if kind == "map":
        value = [[node(key), node(item)] for key, item in json.loads(value)]
    return {"type": kind, "value": value}


def expected(arg):
    return {"status": "ok", **node(arg)}


def map_cases():
    first = ("u32:7", f"u64:{MAX_U64}")
    second = ("i64:-1", "void:")
    third = ("symbol:a", vec("u32:99", "bytes:abcd"))
    fourth = (vec("u32:1"), map_val(("symbol:inner", "bool:true")))
    fifth = (map_val(("symbol:key", "u32:1")), "symbol:outer_result")
    entries = (first, second, third, fourth, fifth)
    sample = map_val(*entries)
    empty = map_val()
    keys, vals = zip(*entries)
    yield Call("new map is empty", "empty", (), expected(empty))
    yield Call("empty map length", "length", (empty,), ok("u32", 0))
    yield Call("heterogeneous map length", "length", (sample,), ok("u32", len(entries)))
    yield Call("empty map keys", "keys", (empty,), expected(vec()))
    yield Call("empty map values", "values", (empty,), expected(vec()))
    yield Call("map keys are in ScVal order", "keys", (sample,), expected(vec(*keys)))
    yield Call("map values are in key order", "values", (sample,), expected(vec(*vals)))
    ordered_symbols = ("symbol:0", "symbol:A", "symbol:_", "symbol:a", "symbol:aaaaaaaaaa")
    symbol_map = map_val(*((key, "void:") for key in ordered_symbols))
    yield Call("symbol ordering uses ASCII across inline and object tags", "keys", (symbol_map,),
               expected(vec(*ordered_symbols)))
    for label, items in (("descending", (second, first)), ("duplicate", (first, first))):
        yield Call(f"typed XDR argument rejects {label} map keys", "length", (map_val(*items),),
                   INVALID_KEY_ORDER)
    descending = map_val(second, first)
    duplicate = map_val(first, first)
    yield Call("typed XDR rejects descending map keys nested inside a vector", "length",
               (map_val(("symbol:outer", vec(descending)),),), INVALID_KEY_ORDER)
    yield Call("typed XDR rejects duplicate map keys nested inside another map", "length",
               (map_val(("symbol:outer", duplicate),),), INVALID_KEY_ORDER)
    yield Call("SDK iterator aligns keys and values", "entries", (sample,),
               expected(vec(*(vec(*entry) for entry in entries))))
    for position, (key, val) in enumerate(entries):
        at = (sample, f"u32:{position}")
        yield Call(f"key at position {position}", "key_at", at, expected(key))
        yield Call(f"value at position {position}", "value_at", at, expected(val))
        yield Call(f"get key at position {position}", "get", (sample, key), expected(val))
        yield Call(f"has key at position {position}", "has", (sample, key), ok("bool", "true"))
        remaining = entries[:position] + entries[position + 1:]
        yield Call(f"delete key at position {position}", "delete", (sample, key),
                   expected(map_val(*remaining)))
    for export in ("key_at", "value_at"):
        for item, index in ((empty, 0), (sample, len(entries)), (sample, (1 << 32) - 1)):
            yield Call(f"{export} out of bounds at {index}", export, (item, f"u32:{index}"),
                       INDEX_BOUNDS)
    missing = "symbol:absent"
    yield Call("missing key is absent", "has", (sample, missing), ok("bool", "false"))
    yield Call("checked get on missing key", "get_opt", (sample, missing), VOID)
    yield Call("checked get on present key", "get_opt", (sample, third[0]), expected(third[1]))
    yield Call("unchecked get on missing key", "get", (sample, missing), MISSING_KEY)
    yield Call("unchecked deletion on missing key", "delete", (sample, missing), MISSING_KEY)
    yield Call("insert into empty map", "put", (empty, *first), expected(map_val(first)))
    for position, key in ((0, "bool:false"), (1, "u64:7"), (4, map_val())):
        # The empty map precedes the fixture's nonempty map key.
        inserted = entries[:position] + ((key, "u32:3"),) + entries[position:]
        yield Call(f"insert sorted key {key}", "put", (sample, key, "u32:3"),
                   expected(map_val(*inserted)))
    replaced = map_val(first, second, (third[0], "bool:true"), fourth, fifth)
    yield Call("put replaces an existing value", "put", (sample, third[0], "bool:true"),
               expected(replaced))
    yield Call("put preserves the original map object", "put_clone",
               (sample, third[0], "bool:true"), expected(vec(sample, replaced)))
    yield Call("get issues fresh aliases for small-valued U64Object", "get_aliases", (),
               expected(vec("u64:1", "u64:1", "bool:true")))
    yield Call("equal key replacement preserves incoming object tag", "replaced_key_alias", (),
               expected(vec("u64:1", "bool:true", "u32:1")))


def memory_cases():
    a, z = "symbol:a", "symbol:zz_long_name"
    one, two, void = f"u64:{MAX_U64}", vec("bytes:01", "symbol:inner"), "void:"
    pair = map_val((a, one), (z, two))
    empty = map_val()
    for prefix in ("dense", "sparse"):
        new = f"{prefix}_new"
        unpack = f"{prefix}_unpack"
        yield Call(f"{prefix} memory constructor accepts empty slices", f"{prefix}_empty", (),
                   expected(empty))
        yield Call(f"{prefix} empty map to empty output", f"{unpack}_empty", (empty,),
                   expected(vec()))
        yield Call(f"{prefix} constructor uses short and long key symbols", new,
                   ("u32:0", one, two), expected(pair))
        yield Call(f"{prefix} allows an empty symbol key", new, ("u32:6", one, two),
                   expected(map_val(("symbol:", one), (a, two))))
        yield Call(f"{prefix} unpacks relative value handles", unpack, (pair, "u32:0"),
                   expected(vec(one, two)))
        yield Call(f"{prefix} unpack issues fresh aliases", "unpack_aliases",
                   (f"bool:{str(prefix == 'sparse').lower()}",),
                   expected(vec("u64:1", "u64:1", "u64:1", "u64:1", "bool:true")))
        for mode, label in ((1, "descending"), (2, "duplicate")):
            yield Call(f"{prefix} rejects {label} construction keys", new,
                       (f"u32:{mode}", one, two), INVALID_KEY_ORDER)
            yield Call(f"{prefix} rejects {label} query keys", unpack, (pair, f"u32:{mode}"),
                       INVALID_KEY_ORDER)
        yield Call(f"{prefix} rejects invalid symbol bytes in construction", new,
                   ("u32:5", one, two), INVALID_SYMBOL)
        yield Call(f"{prefix} unpack rejects a non-symbol map key", unpack,
                   (map_val(("u32:0", one), (a, two)), "u32:0"), UNEXPECTED_TYPE)
    yield Call("dense map retains a void-valued entry", "dense_new", ("u32:0", one, void),
               expected(map_val((a, one), (z, void))))
    yield Call("dense unpack retains a void-valued entry", "dense_unpack",
               (map_val((a, one), (z, void)), "u32:0"), expected(vec(one, void)))
    yield Call("dense unpack requires matching key set", "dense_unpack", (pair, "u32:3"),
               INVALID_KEY_ORDER)
    yield Call("dense unpack checks count before descriptor ordering", "dense_unpack",
               (map_val((a, one)), "u32:1"), UNEXPECTED_SIZE)
    yield Call("dense unpack rejects empty output for nonempty input", "dense_unpack_empty",
               (pair,), UNEXPECTED_SIZE)
    yield Call("sparse map drops a void-valued entry", "sparse_new", ("u32:0", one, void),
               expected(map_val((a, one))))
    yield Call("sparse map drops all void values", "sparse_new", ("u32:0", void, void),
               expected(empty))
    yield Call("sparse ordering applies even to omitted values", "sparse_new",
               ("u32:1", void, void), INVALID_KEY_ORDER)
    yield Call("sparse dup detection applies even to omitted values", "sparse_new",
               ("u32:2", void, void), INVALID_KEY_ORDER)
    yield Call("sparse unpack writes void for absent early key", "sparse_unpack",
               (pair, "u32:3"), expected(vec(void, two)))
    yield Call("sparse unpack writes void for absent late key", "sparse_unpack",
               (pair, "u32:4"), expected(vec(one, void)))
    yield Call("sparse unpack compares arbitrary query bytes", "sparse_unpack",
               (pair, "u32:5"), expected(vec(void, one)))
    yield Call("missing sparse keys may straddle stored keys", "sparse_unpack",
               (pair, "u32:7"), expected(vec(void, void)))
    yield Call("sparse unpack allows omitting all existing keys", "sparse_unpack_empty",
               (pair,), expected(vec()))
    yield Call("sparse empty queries still check stored key types", "sparse_unpack_empty",
               (map_val(("u32:0", one)),), UNEXPECTED_TYPE)


def symbol_cases():
    for name in ("", "a", "_0AZaz_99", "zz_long_name", "a" * 32):
        data = f"bytes:{name.encode('ascii').hex()}"
        yield Call(f"symbol constructor accepts {name!r}", "symbol_new", (data,),
                   ok("symbol", name))
        yield Call(f"symbol object length of {name!r}", "symbol_measure", (data,),
                   ok("u32", len(name)))
    for raw in (b"a!", b"\xff", b"a" * 33):
        yield Call(f"symbol constructor rejects bytes {raw!r}", "symbol_new",
                   (f"bytes:{raw.hex()}",), INVALID_SYMBOL)
    raw = b"zz_long_name"
    data = f"bytes:{raw.hex()}"
    for start, count in ((0, 0), (0, len(raw)), (2, 4), (len(raw), 0)):
        yield Call(f"copy {count} symbol bytes from {start}", "symbol_window",
                   (data, f"u32:{start}", f"u32:{count}"),
                   ok("bytes", raw[start:start + count].hex()))
    yield Call("symbol window outside object", "symbol_window",
               (data, f"u32:{len(raw)}", "u32:1"), INDEX_BOUNDS)
    for name, mode, position in (("a", 0, 0), ("zz_long_name", 0, 1), ("zz_long_name", 1, 0),
                                 ("a", 2, 0), ("a", 5, 1), ("", 6, 0)):
        yield Call(f"look up {name!r} in guest descriptors {mode}", "symbol_index",
                   (f"symbol:{name}", f"u32:{mode}"), ok("u32", position))
    yield Call("symbol lookup reports absence", "symbol_index", ("symbol:missing", "u32:0"),
               MISSING_SYMBOL)


def check_fixture_imports(binary, wasm, inventory):
    required = {
        tuple(target["import"]): target["id"]
        for target in inventory["targets"]
        if target["id"] in SYMBOL_IMPORTS or target.get("module") == "map"
    }
    inspected = run_json(binary, "--inspect", wasm.resolve())
    actual = {(entry["module"], entry["field"]) for entry in inspected["imports"]}
    missing = sorted(required.keys() - actual)
    if missing:
        names = ", ".join(f"{required[key]} ({':'.join(key)})" for key in missing)
        raise ValueError(f"fixture is missing required host imports: {names}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, required=True, help="compiled map ABI fixture")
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

    cases = (*map_cases(), *memory_cases(), *symbol_cases())
    for case in cases:
        try:
            for runner in (args.oracle, args.lean):
                check_result(runner, args.wasm, case)
        except (OSError, subprocess.SubprocessError, ValueError) as error:
            detail = error.stderr if isinstance(error, subprocess.CalledProcessError) else str(error)
            parser.exit(1, f"{case.label}: {detail or error}\n")
    print(f"Lean and the pinned host matched {len(cases)} SDK map and symbol ABI cases")


if __name__ == "__main__":
    main()
