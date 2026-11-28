#!/usr/bin/env python3
"""Compare the scalar-field Wasm imports with Python modular arithmetic."""

import argparse
import json
import operator
from pathlib import Path
import subprocess

from test_int256 import Call, MAX_U256, check_result, ok, typed
from test_vm import MAX_U64, ROOT, run_json


MODULI = {
    "bls": 52435875175126190479447740508185965837690552500527637822603658699938581184513,
    "bn": 21888242871839275222246405745257275088548364400416034343698204186575808495617,
}
ZERO_INVERSE = {"status": "error", "kind": "Crypto", "code": "InvalidInput"}


def cases():
    for curve, modulus in MODULI.items():
        for op, calculate in (("add", operator.add), ("sub", operator.sub), ("mul", operator.mul)):
            export = f"{curve}_{op}"
            for lhs, rhs in (
                (0, 1), (5, 8), ((1 << 56) - 1, 2), (1 << 56, 3), (modulus - 1, 1),
                (modulus, modulus + 1), (modulus + 4, modulus - 3), (MAX_U256, MAX_U256),
            ):
                args = (typed("u256", lhs), typed("u256", rhs))
                yield Call(f"{export}({lhs},{rhs})", export, args, ok("u256", calculate(lhs, rhs) % modulus))
        export = f"{curve}_pow"
        for base, exponent in ((0, 0), (0, 1), (modulus, 9), (modulus + 2, 33),
                               (MAX_U256, (1 << 56) - 1), (MAX_U256, 1 << 56),
                               (modulus - 2, MAX_U64)):
            args = (typed("u256", base), typed("u64", exponent))
            yield Call(f"{export}({base},{exponent})", export, args, ok("u256", pow(base, exponent, modulus)))
        export = f"{curve}_inv"
        for value in (0, 1, 2, modulus - 1, modulus, 2 * modulus, modulus + 2, MAX_U256):
            expected = ok("u256", pow(value, -1, modulus)) if value % modulus else ZERO_INVERSE
            yield Call(f"{export}({value})", export, (typed("u256", value),), expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, required=True)
    parser.add_argument("--oracle", type=Path, required=True)
    parser.add_argument("--lean", type=Path, required=True)
    args = parser.parse_args()

    inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
    pinned = {key: inventory[key] for key in ("protocol", "host_revision")}
    targets = [target for target in inventory["targets"] if "_fr_" in target["id"]]
    try:
        version = run_json(args.oracle, "--version")
        if version != pinned:
            raise ValueError(f"oracle provenance differs from the pinned host: {version!r}")
        inspected = run_json(args.lean, "--inspect", args.wasm.resolve())
        imported = {(entry["module"], entry["field"]) for entry in inspected["imports"]}
        if imported != {tuple(target["import"]) for target in targets}:
            raise ValueError(f"fixture imports do not match the pinned scalar-field imports: {imported!r}")
        vectors = list(cases())
        for case in vectors:
            for runner in (args.oracle, args.lean):
                check_result(runner, args.wasm, case)
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        detail = error.stderr if isinstance(error, subprocess.CalledProcessError) else str(error)
        parser.exit(1, f"{detail or error}\n")
    print(f"Lean and the pinned host matched {len(vectors)} scalar-field cases")


if __name__ == "__main__":
    main()
