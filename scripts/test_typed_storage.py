#!/usr/bin/env python3
"""Compare storage keyed by decoded Soroban values against the pinned host."""

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess

from test_auth import DENIED
from test_authorized_ledger import Call, check_sequence, grant
from test_int256 import ARITH_DOMAIN, VOID, ok, typed
from test_map_abi import expected, map_val
from test_storage import MAX_LIVE_UNTIL, PERSISTENT_INITIAL_TTL, TEMPORARY_INITIAL_TTL
from test_vector_abi import vec
from test_vm import MAX_U64, ROOT, run_json


TEMPORARY = 0
PERSISTENT = 1
INSTANCE = 2
KINDS = (PERSISTENT, TEMPORARY, INSTANCE)
MISSING = {"status": "error", "kind": "Storage", "code": "MissingValue"}
INVALID_LIMITS = {"status": "error", "kind": "Storage", "code": "InvalidInput"}
REQUIRED_IMPORTS = {("l", name) for name in ("_", "0", "1", "2", "7", "f")}
SOURCE = "address:source"
OTHER = "address:other"


@dataclass(frozen=True)
class Ttl:
    label: str
    durability: str
    key: str
    expected: dict

    def wire(self):
        return f"@ttl@{self.durability}@{self.key}"


def u32(value):
    return typed("u32", value)


def u64(value):
    return typed("u64", value)


def boolean(value):
    return typed("bool", str(value).lower())


def call(label, export, *args, result=VOID, grants=()):
    return Call(label, export, grants, args, result)


def put(label, durability, key, value, *, result=None):
    return call(label, "put", u32(durability), key, value,
                result=expected(value) if result is None else result)


def get(label, durability, key, *, result=VOID, strict=False):
    return call(label, "get_strict" if strict else "get", u32(durability), key, result=result)


def has(label, durability, key, result):
    return call(label, "has", u32(durability), key, result=expected(boolean(result)))


def ttl(label, durability, key, value=None):
    return Ttl(label, durability, key, MISSING if value is None else ok("u32", value))


def scalar_cases():
    name = "symbol:Position"
    long_name = "symbol:long_ledger_record_key"
    bytes_key = "bytes:506f736974696f6e"
    string_key = "string:506f736974696f6e"
    values = (u64(MAX_U64), "symbol:written", "bytes:00ff")
    for durability, value in zip(KINDS, values):
        yield get("SDK get returns none for a missing symbol", durability, name)
        yield get("strict get reports missing storage key", durability, name, result=MISSING, strict=True)
        yield put("same symbol in distinct durability", durability, name, value)
    for durability, value in zip(KINDS, values):
        yield get("durabilities retain separate values", durability, name, result=expected(value), strict=True)
    yield call("delete symbol in temporary storage", "del", u32(TEMPORARY), name)
    yield has("temporary deletion is visible", TEMPORARY, name, False)
    yield get("temporary deletion preserves persistent symbol", PERSISTENT, name, result=expected(values[0]))
    yield get("temporary deletion preserves instance symbol", INSTANCE, name, result=expected(values[2]))

    entries = (
        (long_name, "string:00ff"),
        (bytes_key, "u32:7"),
        (string_key, u64(MAX_U64)),
        ("u32:1", "symbol:u32"),
        ("u64:1", "symbol:u64"),
        ("i64:1", "symbol:i64"),
        ("u128:1", "symbol:u128"),
        ("timepoint:1", "symbol:tpoint"),
        ("duration:1", "symbol:duration"),
        (SOURCE, "symbol:source"),
        (OTHER, "symbol:other"),
        (u64(MAX_U64), "symbol:large"),
        ("void:", "symbol:void"),
        ("bool:false", "void:"),
    )
    for key, value in entries:
        yield put(f"store at typed key {key}", PERSISTENT, key, value)
    for key, value in entries:
        yield get(f"retrieve value from typed key {key}", PERSISTENT, key,
                  result=expected(value), strict=True)
    yield has("void value is present until deletion", PERSISTENT, "bool:false", True)
    yield call("delete the key with a stored void value", "del", u32(PERSISTENT), "bool:false")
    yield has("deleted void value is absent", PERSISTENT, "bool:false", False)
    yield get("equal bytes in a symbol key remain distinct", PERSISTENT, name, result=expected(values[0]))
    other_address = ok("address", "02" * 32)
    yield put("store an account address as a value", PERSISTENT, "symbol:Owner", OTHER, result=other_address)
    yield get("read stored account address", PERSISTENT, "symbol:Owner", result=other_address)


def alias_cases():
    for durability in KINDS:
        number = u64(1)
        small = "symbol:inline"
        boxed = "symbol:obj"
        yield put("seed canonical inline storage key", durability, number, small)
        yield call("object form resolves existing inline key", "get_boxed",
                   u32(durability), number, result=expected(small))
        yield call("write through deliberately boxed one", "put_boxed",
                   u32(durability), number, boxed, result=expected(boxed))
        yield get("inline key observes the boxed write", durability, number, result=expected(boxed), strict=True)
        yield call("delete through inline encoding", "del", u32(durability), number)
        yield call("boxed encoding observes the deletion", "get_boxed", u32(durability), number)
        yield call("write fresh key through boxed encoding", "put_boxed",
                   u32(durability), number, boxed, result=expected(boxed))
        yield get("fresh boxed key is accessible inline", durability, number, result=expected(boxed))
        yield get("u128 value of one remains a distinct key", durability, "u128:1")


def value_encoding_cases():
    key = "symbol:BoxedValue"
    for durability in KINDS:
        index = u64(1)
        keeps_object = durability == INSTANCE
        tag = u32(64 if keeps_object else 6)
        reads = expected(vec(tag, tag, boolean(keeps_object), index, index))
        yield call("instance keeps fresh object aliases inside the writing frame",
                   "boxed_value_reads", u32(durability), key, index, result=reads)
        yield call("a later frame reads the stored small value in canonical form",
                   "get_value_wire", u32(durability), key, result=expected(vec(u32(6), index)))


def composite_shape(form, index):
    number = u64(index)
    if form == 0:
        return vec("symbol:Position", number)
    if form == 1:
        return map_val(("symbol:namespace", "symbol:portfolio_long"), ("symbol:shard", number))
    return map_val(("symbol:index", number), ("symbol:portfolio", vec(number, "bytes:00ff")))


def composite_cases():
    forms = ((0, 1, "symbol:vector"), (1, MAX_U64, "symbol:record"), (2, 1, "symbol:deepmap"))
    for form, index, value in forms:
        args = (u32(form), u64(index))
        shape = composite_shape(form, index)
        yield call("SDK produces canonical composite shape", "composite", *args, boolean(False),
                   result=expected(shape))
        yield call("padding and alternate encoding preserve the key", "composite",
                   *args, boolean(True), result=expected(shape))
        for durability in KINDS:
            location = (u32(durability), *args)
            yield call("write under padded composite key", "put_composite",
                       *location, boolean(True), value, result=expected(value))
            yield call("read through rebuilt composite key", "get_composite",
                       *location, boolean(False), result=expected(value))
            yield call("nearby composite key remains absent", "get_composite",
                       u32(durability), u32(form), u64(index ^ 1), boolean(False))
        yield ttl("persistent composite key has an independent TTL",
                  "persistent", shape, PERSISTENT_INITIAL_TTL)
        yield ttl("temporary composite key has an independent TTL",
                  "temporary", shape, TEMPORARY_INITIAL_TTL)
        yield call("delete persistent entry through another handle",
                   "del_composite", u32(PERSISTENT), *args, boolean(False))
        yield call("freshly rebuilt persistent key sees deletion", "get_composite",
                   u32(PERSISTENT), *args, boolean(True))
        yield call("instance slot with equal composite key remains present", "get_composite",
                   u32(INSTANCE), *args, boolean(False), result=expected(value))
        yield ttl("deleted composite TTL probe reports missing", "persistent", shape)


def collection_value_cases():
    kinds = (
        (TEMPORARY, 0, 1, "symbol:VecValue"),
        (PERSISTENT, 1, MAX_U64, "symbol:RecordVal"),
        (INSTANCE, 2, 1, "symbol:NestedVal"),
    )
    for durability, form, index, key in kinds:
        shape = expected(composite_shape(form, index))
        yield call("store a composite value containing object references", "put_composite_value",
                   u32(durability), key, u32(form), u64(index), boolean(True), result=shape)
        yield get("decode composite value in a different Wasm frame",
                  durability, key, result=shape, strict=True)
        yield has("composite value remains present under its key", durability, key, True)
        yield get("other durability remains empty for equal key", (durability + 1) % 3, key)


def rollback_cases():
    write_key = "symbol:AccountBalanceWithLongKey"
    delete_key = "bytes:070809"
    old_value = "symbol:before"
    other_value = "string:74776f"
    new_value = "bool:true"
    for durability in KINDS:
        dur = u32(durability)
        args = (SOURCE, dur, write_key, old_value)
        yield call("reject authorization after tentative typed write", "late_auth", *args, result=DENIED)
        yield has("denied write did not create typed entry", durability, write_key, False)
        yield call("authorized late typed write persists", "late_auth", *args, result=expected(old_value),
                   grants=(grant("late_auth", args),))
        yield put("seed second typed storage entry", durability, delete_key, other_value)
        yield call("arithmetic trap follows update and deletion", "late_overflow", dur, write_key,
                   new_value, delete_key, result=ARITH_DOMAIN)
        yield get("arithmetic trap restored old value", durability, write_key, result=expected(old_value))
        yield get("arithmetic trap restored deleted value", durability, delete_key,
                  result=expected(other_value))


def ttl_cases():
    key = "symbol:long_storage_deadline"
    wide_key = "u128:340282366920938463463374607431768211455"
    other = "bytes:01"
    dur = u32(PERSISTENT)
    yield ttl("new persistent typed slot is missing", "persistent", key)
    yield put("write persistent symbol key", PERSISTENT, key, u64(1))
    yield put("write independent wide key", PERSISTENT, wide_key, u64(2))
    yield ttl("symbol slot gets initial TTL", "persistent", key, PERSISTENT_INITIAL_TTL)
    yield call("legacy threshold below current TTL is a no-op", "extend", dur, key,
               u32(PERSISTENT_INITIAL_TTL - 1), u32(5000))
    yield ttl("threshold no-op leaves symbol TTL intact", "persistent", key, PERSISTENT_INITIAL_TTL)
    yield call("legacy threshold includes equality", "extend", dur, key, u32(PERSISTENT_INITIAL_TTL), u32(5000))
    yield ttl("legacy extension updates this typed slot", "persistent", key, 5000)
    yield put("write same key without replacing TTL", PERSISTENT, key, "bytes:01")
    yield ttl("replacement preserves current TTL", "persistent", key, 5000)
    yield call("v2 extension clamps the requested increase", "extend_v2", key, u32(6000), u32(300), u32(400))
    yield ttl("v2 extension observed on symbol key", "persistent", key, 5400)
    yield call("v2 extension below minimum is a no-op", "extend_v2", key, u32(5480), u32(100), u32(1000))
    yield ttl("v2 minimum no-op leaves prior deadline", "persistent", key, 5400)
    yield call("invalid v2 limits fail before lookup", "extend_v2", other, u32(6000), u32(20), u32(19),
               result=INVALID_LIMITS)
    yield call("valid limits report missing data key", "extend_v2", other, u32(6000), u32(1), u32(19),
               result=MISSING)
    yield call("legacy persistent extension clamps to the protocol limit", "extend",
               dur, key, u32(5400), u32(MAX_LIVE_UNTIL + 1))
    yield ttl("protocol maximum observed on symbol slot", "persistent", key, MAX_LIVE_UNTIL)
    yield ttl("symbol extension leaves wide key TTL intact", "persistent", wide_key, PERSISTENT_INITIAL_TTL)
    yield call("v2 extension of wide object key", "extend_v2", wide_key, u32(5000), u32(1), u32(200))
    yield ttl("wide object key has its own deadline", "persistent", wide_key, PERSISTENT_INITIAL_TTL + 200)
    yield put("same typed key independent under temporary storage", TEMPORARY, key, u64(3))
    yield ttl("temporary symbol slot starts with minimum TTL", "temporary", key, TEMPORARY_INITIAL_TTL)
    yield call("extend temporary symbol key", "extend", u32(TEMPORARY), key,
               u32(TEMPORARY_INITIAL_TTL), u32(100))
    yield ttl("temporary symbol extension observed", "temporary", key, 100)
    yield ttl("temporary extension still leaves persistent key unchanged", "persistent", key, MAX_LIVE_UNTIL)
    yield call("remove temporary storage key", "del", u32(TEMPORARY), key)
    yield ttl("removed temporary slot has no TTL", "temporary", key)


def scenarios():
    return (
        ("scalar type and durability isolation", tuple(scalar_cases())),
        ("canonical inline and object aliases", tuple(alias_cases())),
        ("storage value wire representations", tuple(value_encoding_cases())),
        ("rebuilt vector and map keys", tuple(composite_cases())),
        ("nested values across invocations", tuple(collection_value_cases())),
        ("rollback of typed writes and deletes", tuple(rollback_cases())),
        ("per-key TTL changes", tuple(ttl_cases())),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, required=True, help="compiled typed-storage fixture")
    parser.add_argument("--oracle", type=Path, required=True, help="soroban-host-oracle binary")
    parser.add_argument("--lean", type=Path, required=True, help="soroban-vm binary")
    args = parser.parse_args()
    inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
    pin = {key: inventory[key] for key in ("protocol", "host_revision")}
    try:
        version = run_json(args.oracle, "--version")
        if version != pin:
            raise ValueError(f"oracle provenance differs from the pinned host: {version!r}")
        inspected = run_json(args.lean, "--inspect", args.wasm.resolve())
        imports = {(row["module"], row["field"]) for row in inspected["imports"]}
        if missing := REQUIRED_IMPORTS - imports:
            raise ValueError(f"fixture storage imports missing: {sorted(missing)}")
    except (OSError, subprocess.SubprocessError, KeyError, ValueError) as error:
        parser.exit(1, f"could not audit fixture provenance: {error}")

    total = 0
    for label, cases in scenarios():
        try:
            for binary in (args.oracle, args.lean):
                check_sequence(binary, args.wasm, cases)
        except (OSError, subprocess.SubprocessError, ValueError) as error:
            detail = error.stderr if isinstance(error, subprocess.CalledProcessError) else str(error)
            parser.exit(1, f"{label}: {detail or error}")
        total += len(cases)
        print(f"{label}: matched {len(cases)} steps")
    print(f"Lean and the pinned host matched {total} typed-storage sequence steps")


if __name__ == "__main__":
    main()
