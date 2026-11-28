#!/usr/bin/env python3
"""Compare both Poseidon permutations with the pinned Protocol 30 host."""

import argparse
import json
from pathlib import Path
import subprocess

from test_int256 import MAX_U256, typed
from test_linked_contracts import failure
from test_vector_abi import vec
from test_vm import ROOT, run_json


CRYPTO = failure("Crypto", "InvalidInput")
INDEX = failure("Object", "IndexBounds")
OVERFLOW = failure("Value", "ArithDomain")


def scalars(values):
    return vec(*(typed("u256", value) for value in values))


def matrix(rows):
    return vec(*(scalars(row) for row in rows))


def round_cases():
    for field in ("BN254", "BLS12_381"):
        for width in (2, 3, 4, 8, 12, 16, 20, 24):
            inputs = scalars([MAX_U256, *range(1, width)])
            diag = scalars(7 + i for i in range(width))
            for full, partial in ((0, 0), (0, 1), (2, 0), (2, 3)):
                constants = matrix([[1 + i + j for j in range(width)] for i in range(full + partial)])
                yield ("poseidon2", field, width, 5, full, partial, inputs, diag, constants, None)
        for width in (0, 1, 2, 3, 4, 5, 8):
            inputs = scalars(MAX_U256 - i for i in range(width))
            mds = matrix([[i * width + j + 7 for j in range(width)] for i in range(width)])
            for full, partial in ((0, 0), (0, 1), (2, 0), (2, 3)):
                constants = matrix([[3 + i + j for j in range(width)] for i in range(full + partial)])
                error = INDEX if width == 0 and partial else None
                yield ("poseidon", field, width, 5, full, partial, inputs, mds, constants, error)


def edge_cases():
    inputs = scalars([1, 2])
    wrong_type = vec("u32:1", "u32:2")
    for op, mixing in (("poseidon", matrix([[1, 2], [3, 4]])), ("poseidon2", scalars([1, 2]))):
        yield (op, "BN254", 2, 3, 0, 0, inputs, mixing, vec(), CRYPTO)
        yield (op, "BN254", 2, 5, 1, 0, inputs, mixing, matrix([[0, 0]]), CRYPTO)
        yield (op, "BN254", 2, 5, 2, 2**32 - 1, inputs, mixing, vec(), OVERFLOW)
        yield (op, "BN254", 2, 5, 2, 0, inputs, mixing, vec(), CRYPTO)
        yield (op, "BN254", 2, 5, 0, 0, scalars([1]), mixing, vec(), CRYPTO)
        yield (op, "BN254", 2, 5, 0, 0, wrong_type, mixing, vec(), CRYPTO)
        yield (op, "BN254", 2, 5, 0, 0, inputs, wrong_type, vec(), CRYPTO)
        yield (op, "BN254", 2, 5, 0, 0, inputs, mixing, vec("u32:1"), CRYPTO)
        for row in ([], [0], [0, 1, 2]):
            # Poseidon2 reads only the first constant in a partial round.
            error = (None if row else INDEX) if op == "poseidon2" else CRYPTO
            yield (op, "BN254", 2, 5, 0, 1, inputs, mixing, matrix([row]), error)
        yield (op, "bogus", 2, 5, 0, 0, inputs, mixing, vec(), CRYPTO)

    yield ("poseidon2", "BN254", 5, 5, 0, 0, scalars([1] * 5), scalars([1] * 5), vec(), CRYPTO)
    ragged = matrix([[1], [2, 3]])
    yield ("poseidon", "BN254", 2, 5, 0, 0, inputs, ragged, vec(), None)
    yield ("poseidon", "BN254", 2, 5, 0, 1, inputs, ragged, matrix([[0, 0]]), CRYPTO)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, required=True)
    parser.add_argument("--oracle", type=Path, required=True)
    parser.add_argument("--lean", type=Path, required=True)
    args = parser.parse_args()
    inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
    pinned = {key: inventory[key] for key in ("protocol", "host_revision")}
    cases = [*round_cases(), *edge_cases()]
    try:
        if run_json(args.oracle, "--version") != pinned:
            raise ValueError("oracle provenance differs from the pinned host")
        imports = run_json(args.lean, "--inspect", args.wasm.resolve())["imports"]
        if {(entry["module"], entry["field"]) for entry in imports} != {("c", "p"), ("c", "q")}:
            raise ValueError("the fixture imports differ from the expected Poseidon operations")
        for (op, field, width, degree, full, partial, inputs, mixing, constants, error) in cases:
            words = tuple(f"u32:{n}" for n in (width, degree, full, partial))
            request = ("--int256", args.wasm.resolve(), op, inputs, f"symbol:{field}", *words,
                       mixing, constants)
            native = run_json(args.oracle, *request)
            lean = run_json(args.lean, *request)
            expected = native == error if error else native["status"] == "ok"
            if not expected or lean != native:
                label = f"{op} {field} width {width} with {full} full and {partial} partial rounds"
                raise ValueError(f"{label}: expected {error or 'success'}, native {native}, Lean {lean}")
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        detail = error.stderr if isinstance(error, subprocess.CalledProcessError) else str(error)
        parser.exit(1, f"{detail or error}\n")
    print(f"Lean and the pinned host matched {len(cases)} Poseidon fixture cases")


if __name__ == "__main__":
    main()
