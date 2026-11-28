#!/usr/bin/env python3
"""Compare SDK 256-bit conversions and arithmetic on the pinned host and Lean."""

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess

from test_vm import MAX_U64, ROOT, run_json


MAX_U256 = (1 << 256) - 1
MIN_I256 = -(1 << 255)
MAX_I256 = (1 << 255) - 1
UNSIGNED_INLINE_MAX = (1 << 56) - 1
SIGNED_INLINE_MIN = -(1 << 55)
SIGNED_INLINE_MAX = (1 << 55) - 1
MIXED_WORDS = (0x89ABCDEF01234567, 0x76543210FEDCBA98, 0x8001020304050607, 0x08090A0B0C0D0E0F)

ARITH_DOMAIN = {"status": "error", "kind": "Object", "code": "ArithDomain"}
UNEXPECTED_SIZE = {"status": "error", "kind": "Object", "code": "UnexpectedSize"}


def i64(bits):
    return bits - (1 << 64) if bits >> 63 else bits


def word_hex(word):
    return f"{word & MAX_U256:064x}"


def encode(kind, value):
    return word_hex(value) if kind in ("u256", "i256") else str(value)


def typed(kind, value):
    return f"{kind}:{encode(kind, value)}"


def ok(kind, value):
    return {"status": "ok", "type": kind, "value": encode(kind, value)}


VOID = ok("void", "")


@dataclass(frozen=True)
class Call:
    label: str
    export: str
    args: tuple[str, ...]
    expected: dict

    def wire(self, wasm):
        return ("--int256", wasm.resolve(), self.export, *self.args)


def conversion_cases():
    mixed_hex = "".join(f"{limb:016x}" for limb in MIXED_WORDS)
    for data, length in (("", 0), ("AB", 1), (mixed_hex, 32)):
        yield Call(f"bytes length {length}", "byte_len", (typed("bytes", data),), ok("u32", length))
    narrow_words = (0x8000000000000001, MAX_U64)
    for prefix, kind in (("u", "u64"), ("i", "i64")):
        cast = i64 if prefix == "i" else int
        high, *low = MIXED_WORDS
        parts = (typed(kind, cast(high)), *(typed("u64", limb) for limb in low))
        narrow_args = tuple(typed("u64", limb) for limb in narrow_words)
        for limb, value in enumerate(MIXED_WORDS):
            selector = typed("u64", limb)
            yield Call(f"{prefix} parts limb {limb}", f"{prefix}_parts",
                       (*parts, selector), ok(kind, cast(value)))
            yield Call(f"{prefix} big-endian limb {limb}", f"{prefix}_bytes",
                       (typed("bytes", mixed_hex), selector), ok(kind, cast(value)))
        for limb, value in enumerate(narrow_words, start=2):
            yield Call(f"{prefix} narrow limb {limb}", f"{prefix}_narrow",
                       (*narrow_args, typed("u64", limb)), ok(kind, cast(value)))
        for length in (0, 31, 33):
            yield Call(f"{prefix} wrong byte length {length}", f"{prefix}_bytes",
                       (typed("bytes", "00" * length), "u64:0"), UNEXPECTED_SIZE)

    positive_words = (1 << 62, 7)
    for limb, value in enumerate(positive_words, start=2):
        yield Call(f"positive signed narrow limb {limb}", "i_narrow",
                   (*(typed("u64", word) for word in positive_words), typed("u64", limb)),
                   ok("i64", value))

    for prefix, kind, cases in (
        ("u", "u256", ((0, 12), (UNSIGNED_INLINE_MAX, 12), (UNSIGNED_INLINE_MAX + 1, 70),
                       (MAX_U256, 70))),
        ("i", "i256", ((0, 13), (-1, 13), (SIGNED_INLINE_MIN, 13), (SIGNED_INLINE_MAX, 13),
                       (SIGNED_INLINE_MIN - 1, 71), (SIGNED_INLINE_MAX + 1, 71),
                       (MIN_I256, 71), (MAX_I256, 71))),
    ):
        for value, tag in cases:
            yield Call(f"{prefix} byte tag for {value}", f"{prefix}_bytes_tag",
                       (typed("bytes", word_hex(value)),), ok("u64", tag))
            yield Call(f"{prefix} typed roundtrip for {value}", f"{prefix}_identity",
                       (typed(kind, value),), ok(kind, value))


def arithmetic_cases():
    for prefix, kind, operation, lhs, rhs, expected in (
        ("u", "u256", "add", 19, 23, 42),
        ("u", "u256", "add", UNSIGNED_INLINE_MAX, 1, UNSIGNED_INLINE_MAX + 1),
        ("u", "u256", "add", (1 << 192) - 1, 1, 1 << 192),
        ("u", "u256", "add", MAX_U256 - 1, 1, MAX_U256),
        ("u", "u256", "add", MAX_U256, 1, ARITH_DOMAIN),
        ("u", "u256", "sub", 1 << 192, 1, (1 << 192) - 1),
        ("u", "u256", "sub", 0, 1, ARITH_DOMAIN),
        ("u", "u256", "mul", 1 << 128, (1 << 128) - 1, (1 << 256) - (1 << 128)),
        ("u", "u256", "mul", 1 << 128, 1 << 128, ARITH_DOMAIN),
        ("u", "u256", "div", MAX_U256, 2, MAX_U256 // 2),
        ("u", "u256", "div", 42, 0, ARITH_DOMAIN),
        ("u", "u256", "rem_euclid", MAX_U256, 256, 255),
        ("u", "u256", "rem_euclid", 42, 0, ARITH_DOMAIN),
        ("u", "u256", "pow", 2, 255, 1 << 255),
        ("u", "u256", "pow", 2, 256, ARITH_DOMAIN),
        ("u", "u256", "shl", MAX_U256, 1, MAX_U256 - 1),
        ("u", "u256", "shl", 1, 255, 1 << 255),
        ("u", "u256", "shl", 1, 256, ARITH_DOMAIN),
        ("u", "u256", "shr", MAX_U256, 255, 1),
        ("u", "u256", "shr", MAX_U256, 256, ARITH_DOMAIN),
        ("u", "u256", "checked_add", MAX_U256 - 1, 1, MAX_U256),
        ("u", "u256", "checked_add", MAX_U256, 1, VOID),
        ("u", "u256", "checked_sub", MAX_U256, MAX_U256, 0),
        ("u", "u256", "checked_sub", 0, 1, VOID),
        ("u", "u256", "checked_mul", MAX_U256, 1, MAX_U256),
        ("u", "u256", "checked_mul", MAX_U256, 2, VOID),
        ("u", "u256", "checked_pow", 0, 0, 1),
        ("u", "u256", "checked_pow", 2, 255, 1 << 255),
        ("u", "u256", "checked_pow", 2, 256, VOID),
        ("i", "i256", "add", -19, 23, 4),
        ("i", "i256", "add", SIGNED_INLINE_MIN, -1, SIGNED_INLINE_MIN - 1),
        ("i", "i256", "add", MAX_I256, 1, ARITH_DOMAIN),
        ("i", "i256", "add", MIN_I256, -1, ARITH_DOMAIN),
        ("i", "i256", "sub", MIN_I256 + 1, 1, MIN_I256),
        ("i", "i256", "sub", MIN_I256, 1, ARITH_DOMAIN),
        ("i", "i256", "sub", MAX_I256, -1, ARITH_DOMAIN),
        ("i", "i256", "mul", -(1 << 128), 1 << 127, MIN_I256),
        ("i", "i256", "mul", MIN_I256, -1, ARITH_DOMAIN),
        ("i", "i256", "div", -7, 3, -2),
        ("i", "i256", "div", -7, -3, 2),
        ("i", "i256", "div", MIN_I256, 2, -(1 << 254)),
        ("i", "i256", "div", MIN_I256, -1, ARITH_DOMAIN),
        ("i", "i256", "div", -7, 0, ARITH_DOMAIN),
        ("i", "i256", "rem_euclid", -7, 3, 2),
        ("i", "i256", "rem_euclid", -7, -3, 2),
        ("i", "i256", "rem_euclid", MIN_I256, -1, ARITH_DOMAIN),
        ("i", "i256", "rem_euclid", -7, 0, ARITH_DOMAIN),
        ("i", "i256", "pow", -2, 255, MIN_I256),
        ("i", "i256", "pow", 2, 255, ARITH_DOMAIN),
        ("i", "i256", "shl", MAX_I256, 1, -2),
        ("i", "i256", "shl", 1, 255, MIN_I256),
        ("i", "i256", "shl", 1, 256, ARITH_DOMAIN),
        ("i", "i256", "shr", -3, 1, -2),
        ("i", "i256", "shr", MIN_I256, 255, -1),
        ("i", "i256", "shr", MIN_I256, 256, ARITH_DOMAIN),
        ("i", "i256", "checked_add", SIGNED_INLINE_MAX, 1, SIGNED_INLINE_MAX + 1),
        ("i", "i256", "checked_add", MAX_I256, 1, VOID),
        ("i", "i256", "checked_add", MIN_I256, -1, VOID),
        ("i", "i256", "checked_sub", MAX_I256 - 1, -1, MAX_I256),
        ("i", "i256", "checked_sub", MAX_I256, -1, VOID),
        ("i", "i256", "checked_sub", MIN_I256, 1, VOID),
        ("i", "i256", "checked_mul", MIN_I256, 1, MIN_I256),
        ("i", "i256", "checked_mul", MIN_I256, -1, VOID),
        ("i", "i256", "checked_pow", -2, 3, -8),
        ("i", "i256", "checked_pow", -2, 255, MIN_I256),
        ("i", "i256", "checked_pow", 2, 255, VOID),
    ):
        export = f"{prefix}_{operation}"
        rhs_kind = "u32" if operation in ("pow", "shl", "shr", "checked_pow") else kind
        args = (typed(kind, lhs), typed(rhs_kind, rhs))
        result = ok(kind, expected) if isinstance(expected, int) else expected
        yield Call(f"{export}({lhs}, {rhs})", export, args, result)


CASES = (*conversion_cases(), *arithmetic_cases())


def check_result(binary, wasm, case):
    result = run_json(binary, *case.wire(wasm))
    if result != case.expected:
        raise ValueError(f"{binary.name}: expected {case.expected!r}, got {result!r}")


def check_fixture_imports(binary, wasm, inventory):
    auxiliary_ids = {"host:bytes_get", "host:bytes_len"}
    required = {
        tuple(target["import"]): target["id"]
        for target in inventory["targets"]
        if "import" in target and target["eligible"]
        and ("u256" in target["id"] or "i256" in target["id"] or target["id"] in auxiliary_ids)
    }
    inspected = run_json(binary, "--inspect", wasm.resolve())
    actual = {(entry["module"], entry["field"]) for entry in inspected["imports"]}
    missing = sorted(required.keys() - actual)
    if missing:
        names = ", ".join(f"{required[key]} ({':'.join(key)})" for key in missing)
        raise ValueError(f"fixture is missing required host imports: {names}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, required=True, help="compiled int256 fixture")
    parser.add_argument("--oracle", type=Path, required=True, help="soroban-host-oracle binary")
    parser.add_argument("--lean", type=Path, required=True, help="soroban-vm binary")
    args = parser.parse_args()
    inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
    expected_version = {key: inventory[key] for key in ("protocol", "host_revision")}
    try:
        version = run_json(args.oracle, "--version")
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        parser.exit(1, f"could not verify oracle provenance: {error}\n")
    if version != expected_version:
        parser.exit(1, f"oracle provenance differs from the pinned host: {version!r}\n")

    try:
        check_fixture_imports(args.lean, args.wasm, inventory)
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        parser.exit(1, f"could not verify fixture imports: {error}\n")

    for case in CASES:
        try:
            for runner in (args.oracle, args.lean):
                check_result(runner, args.wasm, case)
        except (OSError, subprocess.SubprocessError, ValueError) as error:
            detail = error.stderr if isinstance(error, subprocess.CalledProcessError) else str(error)
            parser.exit(1, f"{case.label}: {detail or error}\n")
    print(f"Lean and the pinned host matched {len(CASES)} SDK int256 cases")


if __name__ == "__main__":
    main()
