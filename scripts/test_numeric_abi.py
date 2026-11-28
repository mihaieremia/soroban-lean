#!/usr/bin/env python3
"""Compare SDK 128-bit, timepoint and duration conversions on the pinned host and Lean."""

import argparse
import json
from pathlib import Path
import subprocess

from test_int256 import Call, SIGNED_INLINE_MAX, SIGNED_INLINE_MIN, check_result, ok, typed
from test_vm import MAX_SMALL_U64, MAX_U64, ROOT, run_json


REQUIRED_IMPORTS = {("i", field) for field in "345678DEFG"}
U128_VALUES = (
    0, 1, MAX_SMALL_U64, MAX_SMALL_U64 + 1, MAX_U64, 1 << 64,
    0x89ABCDEF0123456776543210FEDCBA98, (1 << 128) - 1,
)
I128_VALUES = (
    0, -1, SIGNED_INLINE_MIN, SIGNED_INLINE_MIN - 1, SIGNED_INLINE_MAX,
    SIGNED_INLINE_MAX + 1, 1 << 64, -(1 << 64) - 1, -(1 << 127),
    (1 << 127) - 1, -0x76543210FEDCBA9889ABCDEF01234568,
)
TIME_VALUES = (0, 1, MAX_SMALL_U64, MAX_SMALL_U64 + 1, MAX_U64)


def integer_cases():
    for value_type, high_type, values, small_min, small_max, small_tag, object_tag in (
        ("u128", "u64", U128_VALUES, 0, MAX_SMALL_U64, 10, 68),
        ("i128", "i64", I128_VALUES, SIGNED_INLINE_MIN, SIGNED_INLINE_MAX, 11, 69),
    ):
        prefix = value_type[0]
        for value in values:
            high, low = value >> 64, value & MAX_U64
            parts = (typed(high_type, high), typed("u64", low))
            args = (typed(value_type, value),)
            tag = small_tag if small_min <= value <= small_max else object_tag
            yield Call(f"{value_type} from limbs: {value}", f"{prefix}_parts",
                       parts, ok(value_type, value))
            yield Call(f"{value_type} high limb: {value}", f"{prefix}_high",
                       args, ok(high_type, high))
            yield Call(f"{value_type} low limb: {value}", f"{prefix}_low",
                       args, ok("u64", low))
            yield Call(f"{value_type} representation tag: {value}", f"{prefix}_tag",
                       args, ok("u32", tag))


def time_cases():
    for kind, small_tag, object_tag in (("timepoint", 8, 66), ("duration", 9, 67)):
        for value in TIME_VALUES:
            seconds = (typed("u64", value),)
            tag = small_tag if value <= MAX_SMALL_U64 else object_tag
            yield Call(f"{kind} from seconds: {value}", f"{kind}_from", seconds, ok(kind, value))
            yield Call(f"{kind} into seconds: {value}", f"{kind}_into",
                       (typed(kind, value),), ok("u64", value))
            yield Call(f"{kind} representation tag: {value}", f"{kind}_tag",
                       seconds, ok("u32", tag))


def check_fixture_imports(binary, wasm):
    inspected = run_json(binary, "--inspect", wasm.resolve())
    actual = {(entry["module"], entry["field"]) for entry in inspected["imports"]}
    missing = sorted(REQUIRED_IMPORTS - actual)
    if missing:
        names = ", ".join(f"{module}:{field}" for module, field in missing)
        raise ValueError(f"fixture is missing required host imports: {names}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, required=True, help="compiled numeric-ABI fixture")
    parser.add_argument("--oracle", type=Path, required=True, help="soroban-host-oracle binary")
    parser.add_argument("--lean", type=Path, required=True, help="soroban-vm binary")
    args = parser.parse_args()
    inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
    pinned = {key: inventory[key] for key in ("protocol", "host_revision")}
    try:
        version = run_json(args.oracle, "--version")
        if version != pinned:
            raise ValueError(f"oracle provenance differs from the pinned host: {version!r}")
        check_fixture_imports(args.lean, args.wasm)
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        parser.exit(1, f"fixture setup failed: {error}\n")

    cases = (*integer_cases(), *time_cases())
    for case in cases:
        try:
            for runner in (args.oracle, args.lean):
                check_result(runner, args.wasm, case)
        except (OSError, subprocess.SubprocessError, ValueError) as error:
            detail = error.stderr if isinstance(error, subprocess.CalledProcessError) else str(error)
            parser.exit(1, f"{case.label}: {detail or error}\n")
    print(f"Lean and the pinned host matched {len(cases)} SDK numeric-ABI cases")


if __name__ == "__main__":
    main()
