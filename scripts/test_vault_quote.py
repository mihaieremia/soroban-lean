#!/usr/bin/env python3
"""Compare SDK struct conversions and full-width vault arithmetic against the pinned host."""

import argparse
import json
from pathlib import Path
from random import Random
import subprocess

from test_int256 import Call, check_result, typed, word_hex
from test_map_abi import expected, map_val
from test_vm import ROOT, run_json


MAX_U128 = (1 << 128) - 1
BPS_SCALE = 10_000


def quote_case(label, assets, total_shares, shares, fee_bps):
    market = map_val(("symbol:assets", typed("u128", assets)),
                     ("symbol:fee_bps", typed("u32", fee_bps)),
                     ("symbol:shares", typed("u128", total_shares)))
    position = map_val(("symbol:shares", typed("u128", shares)))
    if total_shares == 0:
        result = {"status": "error", "kind": "Contract", "code": 1}
    elif shares > total_shares:
        result = {"status": "error", "kind": "Contract", "code": 2}
    elif fee_bps > BPS_SCALE:
        result = {"status": "error", "kind": "Contract", "code": 3}
    else:
        numerator = shares * assets
        gross = numerator // total_shares
        fee, remainder = divmod(gross * fee_bps, BPS_SCALE)
        fee += bool(remainder)
        result = expected(map_val(
            ("symbol:fee", typed("u128", fee)),
            ("symbol:gross", typed("u128", gross)),
            ("symbol:net", typed("u128", gross - fee)),
            ("symbol:numerator", f"u256:{word_hex(numerator)}"),
        ))
    return Call(label, "quote", (market, position), result)


def cases():
    for args in (
        ("empty market", 100, 0, 0, 25),
        ("shares exceed supply", 100, 10, 11, 25),
        ("fee exceeds scale", 100, 10, 1, BPS_SCALE + 1),
        ("empty market guard takes precedence", 100, 0, 1, BPS_SCALE + 1),
        ("excess shares guard takes precedence", 100, 10, 11, BPS_SCALE + 1),
        ("zero assets", 0, MAX_U128, MAX_U128, 1),
        ("zero shares", MAX_U128, MAX_U128, 0, 1),
        ("floor and ceil both round", 10, 3, 1, 25),
        ("ceil equals gross for one unit", 1, 1, 1, 1),
        ("exact fee division", 120_000, 10, 2, 25),
        ("fee just above a whole unit", 10_001, 1, 1, 1),
        ("full fee", 101, 17, 7, BPS_SCALE),
        ("zero fee", 101, 17, 7, 0),
        ("last inline U256 numerator", (1 << 56) - 1, 1, 1, 100),
        ("first object U256 numerator", 1 << 56, 1, 1, 100),
        ("product at 2^128", 1 << 64, 1 << 64, 1 << 64, 3),
        ("exact maximal U256 intermediate from U128 operands", MAX_U128, MAX_U128, MAX_U128, 1),
        ("maximal gross and full fee", MAX_U128, MAX_U128, MAX_U128, BPS_SCALE),
        ("full-precision division with remainder", MAX_U128, MAX_U128 - 4, MAX_U128 - 5, 333),
    ):
        yield quote_case(*args)

    rng = Random(30)
    for index in range(64):
        width = 1 + 2 * index
        assets = rng.getrandbits(width)
        supply = rng.getrandbits(128) or 1
        shares = rng.randrange(supply + 1)
        fee_bps = rng.randrange(BPS_SCALE + 1)
        yield quote_case(f"deterministic case {index}", assets, supply, shares, fee_bps)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, required=True)
    parser.add_argument("--oracle", type=Path, required=True)
    parser.add_argument("--lean", type=Path, required=True)
    args = parser.parse_args()
    protocol = json.loads((ROOT / "coverage/protocol-30.json").read_text())
    pinned = {name: protocol[name] for name in ("protocol", "host_revision")}
    required = {
        "host:u256_add", "host:u256_sub", "host:u256_mul", "host:u256_div",
        "host:obj_from_u256_pieces", "host:sparse_map_unpack_to_linear_memory",
        "host:map_new_from_linear_memory",
    }
    vectors = list(cases())
    try:
        if run_json(args.oracle, "--version") != pinned:
            raise ValueError("oracle provenance differs from the pinned host")
        imports = run_json(args.lean, "--inspect", args.wasm.resolve())["imports"]
        actual = {(entry["module"], entry["field"]) for entry in imports}
        for target in protocol["targets"]:
            if target["id"] in required and tuple(target["import"]) not in actual:
                raise ValueError(f"fixture does not import {target['id']}")
        for case in vectors:
            for runner in (args.oracle, args.lean):
                try:
                    check_result(runner, args.wasm, case)
                except ValueError as error:
                    raise ValueError(f"{case.label}: {error}") from error
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        detail = error.stderr if isinstance(error, subprocess.CalledProcessError) else str(error)
        parser.exit(1, f"{detail or error}\n")
    print(f"Lean and the pinned host matched {len(vectors)} SDK vault-quote cases")


if __name__ == "__main__":
    main()
