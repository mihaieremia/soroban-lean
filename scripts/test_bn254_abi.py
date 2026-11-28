#!/usr/bin/env python3
"""Compare BN254 G1 operations and the pairing check with the pinned Protocol 30 host."""

import argparse
import json
from pathlib import Path
import subprocess

from test_int256 import Call, MAX_U256, check_result, ok, typed
from test_linked_contracts import failure
from test_vector_abi import vec
from test_vm import ROOT, run_json


FP = 21888242871839275222246405745257275088696311157297823662689037894645226208583
FR = 21888242871839275222246405745257275088548364400416034343698204186575808495617
CRYPTO = failure("Crypto", "InvalidInput")
BAD_MEMBER = failure("Value", "UnexpectedType")
TRUE = ok("bool", "true")
FALSE = ok("bool", "false")


def point(*coordinates):
    return "".join(f"{coordinate:064x}" for coordinate in coordinates)


def bytes_arg(encoding):
    return typed("bytes", encoding)


def points(*encodings):
    return vec(*(bytes_arg(encoding) for encoding in encodings))


def scalars(*values):
    return vec(*(typed("u256", value) for value in values))


G = point(1, 2)
NEG_G = point(1, FP - 2)
INFINITY = point(0, 0)
OFF_CURVE = point(1, 3)
# Standard BN254 generator in Ethereum's imaginary-first encoding.
Q = point(
    11559732032986387107991004021392285783925812861821192530917403151452391805634,
    10857046999023057135944570762232829481370756359578518086990519993285655852781,
    4082367875863433681332203403145435568316851327593401208105741076214120093531,
    8495653923123431417604973247489272438418190587263600148770280649306958101930,
)
# Affine doubling on the twist over Fp[i].
DOUBLE_Q = point(
    14583779054894525174450323658765874724019480979794335525732096752006891875705,
    18029695676650738226693292988307914797657423701064905010927197838374790804409,
    11474861747383700316476719153975578001603231366361248090558603872215261634898,
    2140229616977736810657479771656733941598412651537078903776637920509952744750,
)
G2_INFINITY = point(0, 0, 0, 0)
# x = 1 on y² = x³ + 3/(9 + i), with a root outside the prime-order subgroup.
OUTSIDE_SUBGROUP = point(
    0, 1,
    5912654199736721486680175016176231956195085055698687135131307249486702594212,
    18278151005453108793778860132295291098363647455926340152056652516292830556603,
)
# Affine doubling of (1,2) has slope 3/4.
SLOPE = (3 * pow(4, -1, FP)) % FP
DOUBLE_X = (SLOPE * SLOPE - 2) % FP
DOUBLE_Y = (SLOPE * (1 - DOUBLE_X) - 2) % FP
DOUBLE_G = point(DOUBLE_X, DOUBLE_Y)
NEG_DOUBLE_G = point(DOUBLE_X, (-DOUBLE_Y) % FP)


def cases():
    for label, left, right, result in (
        ("double", G, G, DOUBLE_G),
        ("cancel", NEG_G, G, INFINITY),
        ("identity", INFINITY, G, G),
    ):
        yield Call(label, "add", (bytes_arg(left), bytes_arg(right)), ok("bytes", result))
    yield Call("add off curve", "add", (bytes_arg(G), bytes_arg(OFF_CURVE)), CRYPTO)
    for scalar, result in ((0, INFINITY), (1, G), (2, DOUBLE_G), (FR, INFINITY),
                           (FR + 2, DOUBLE_G), (FR - 1, NEG_G)):
        yield Call(f"mul {scalar}", "mul", (bytes_arg(G), typed("u256", scalar)), ok("bytes", result))
    yield Call("large scalar times identity", "mul",
               (bytes_arg(INFINITY), typed("u256", MAX_U256)), ok("bytes", INFINITY))
    yield Call("MSM with mixed representations", "msm",
               (points(G, NEG_G, INFINITY), scalars(FR + 3, 1, MAX_U256)), ok("bytes", DOUBLE_G))
    for label, args, expected in (
        ("MSM empty", (vec(), vec()), CRYPTO),
        ("MSM mismatch", (points(G), scalars(1, 2)), CRYPTO),
        ("MSM validates members first", (vec("u32:1"), vec()), BAD_MEMBER),
        ("MSM bad scalar", (points(G), vec("i32:1")), BAD_MEMBER),
    ):
        yield Call(label, "msm", args, expected)
    for label, encoding, expected in (
        ("generator", G, TRUE),
        ("identity", INFINITY, TRUE),
        ("canonical off curve", OFF_CURVE, FALSE),
        ("out of range x", point(FP, 2), CRYPTO),
        ("out of range y", point(1, FP), CRYPTO),
        ("reserved flags", point(2**254, 2), CRYPTO),
        ("short encoding", G[:-2], CRYPTO),
    ):
        yield Call(label, "on_curve", (bytes_arg(encoding),), expected)
    for label, left, right, expected in (
        ("nontrivial", points(G), points(Q), FALSE),
        ("identity left", points(INFINITY), points(Q), TRUE),
        ("identity right", points(G), points(G2_INFINITY), TRUE),
        ("cancel", points(G, NEG_G), points(Q, Q), TRUE),
        ("bilinearity in G1", points(NEG_DOUBLE_G, G, G), points(Q, Q, Q), TRUE),
        ("bilinearity across G1 and G2", points(NEG_DOUBLE_G, G), points(Q, DOUBLE_Q), TRUE),
        ("unequal aggregate", points(DOUBLE_G, NEG_G), points(Q, Q), FALSE),
        ("empty", vec(), vec(), CRYPTO),
        ("length checked first", vec("u32:1"), vec(), CRYPTO),
        ("wrong member type", points(G), vec("u32:1"), BAD_MEMBER),
        ("off-curve twist", points(G), points(point(0, 1, 0, 1)), CRYPTO),
        ("noncanonical twist", points(G), points(point(FP, 0, 0, 0)), CRYPTO),
        ("wrong subgroup even with identity left", points(INFINITY), points(OUTSIDE_SUBGROUP), CRYPTO),
    ):
        yield Call(label, "pairing", (left, right), expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, required=True)
    parser.add_argument("--oracle", type=Path, required=True)
    parser.add_argument("--lean", type=Path, required=True)
    args = parser.parse_args()
    inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
    pinned = {key: inventory[key] for key in ("protocol", "host_revision")}
    vectors = list(cases())
    try:
        if run_json(args.oracle, "--version") != pinned:
            raise ValueError("oracle provenance differs from the pinned host")
        imports = run_json(args.lean, "--inspect", args.wasm.resolve())["imports"]
        if {(entry["module"], entry["field"]) for entry in imports} != {
            ("c", field) for field in ("m", "n", "o", "r", "z")
        }:
            raise ValueError("the fixture imports differ from the expected BN254 operations")
        for case in vectors:
            check_result(args.oracle, args.wasm, case)
            check_result(args.lean, args.wasm, case)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        detail = error.stderr if isinstance(error, subprocess.CalledProcessError) else str(error)
        parser.exit(1, f"{detail or error}\n")
    print(f"Lean and the pinned host matched {len(vectors)} BN254 fixture cases")


if __name__ == "__main__":
    main()
