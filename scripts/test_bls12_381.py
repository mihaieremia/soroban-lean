#!/usr/bin/env python3
"""Compare BLS12-381 Wasm imports against the pinned Protocol 30 host."""

import argparse
import json
from pathlib import Path
import subprocess

from test_int256 import typed
from test_vector_abi import vec
from test_vm import ROOT, run_json


PRIME = int("1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241"
            "eabfffeb153ffffb9feffffffffaaab", 16)
ORDER = 52435875175126190479447740508185965837690552500527637822603658699938581184513
INVALID = {"status": "error", "kind": "Crypto", "code": "InvalidInput"}
BAD_ARG = {"status": "error", "kind": "Value", "code": "InvalidInput"}
WRONG_TYPE = {"status": "error", "kind": "Value", "code": "UnexpectedType"}
TRUE = {"status": "ok", "type": "bool", "value": "true"}
FALSE = {"status": "ok", "type": "bool", "value": "false"}

# IETF BLS12-381 generators, with G2 components in imaginary-first wire order.
GENERATORS = (
    "17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586"
    "c55e83ff97a1aeffb3af00adb22c6bb"
    "08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3ed"
    "d03cc744a2888ae40caa232946c5e7e1",
    "13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f504933"
    "4cf11213945d57e5ac7d055d042b7e"
    "024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d177"
    "0bac0326a805bbefd48056c8c121bdb8"
    "0606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af267492ab572e99ab"
    "3f370d275cec1da1aaa9075ff05f79be"
    "0ce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a76d429a695160d12c"
    "923ac9cc3baca289e193548608b82801",
)


def field(*components):
    return "".join(f"{component:096x}" for component in components)


def encoded(value):
    return "bytes:" + value


def ok_bytes(value):
    return {"status": "ok", "type": "bytes", "value": value}


def group_cases():
    for group, point in enumerate(GENERATORS, 1):
        prefix = f"g{group}_"
        element_size = 48 * group
        infinity = "40" + "00" * (2 * element_size - 1)
        finite_off_curve = "00" * (2 * element_size)
        p, inf = encoded(point), encoded(infinity)
        zero, one, two = (typed("u256", n) for n in range(3))
        for name in ("on_curve", "subgroup"):
            yield prefix + name, (p,), TRUE
            yield prefix + name, (inf,), TRUE
            for invalid in ("", "80" + infinity[2:], "41" + infinity[2:],
                            field(PRIME) + point[96:]):
                yield prefix + name, (encoded(invalid),), INVALID
        yield prefix + "on_curve", (encoded(finite_off_curve),), FALSE
        yield prefix + "subgroup", (encoded(finite_off_curve),), INVALID
        yield prefix + "on_curve", ("u32:1",), BAD_ARG
        yield prefix + "add", ("bytes:", "u32:1"), BAD_ARG
        yield prefix + "mul", ("bytes:", "u32:1"), BAD_ARG
        yield prefix + "msm", (vec("bytes:"), "u32:1"), BAD_ARG
        yield prefix + "add", (p, inf), ok_bytes(point)
        yield prefix + "add", (p, p), None
        yield prefix + "mul", (p, zero), ok_bytes(infinity)
        yield prefix + "mul", (p, one), ok_bytes(point)
        yield prefix + "mul", (p, two), None
        yield prefix + "mul", (p, typed("u256", ORDER + 1)), ok_bytes(point)
        yield prefix + "msm", (vec(p, inf), vec(one, two)), ok_bytes(point)
        yield prefix + "msm", (vec(p, p), vec(two, one)), None
        yield prefix + "msm", (vec(), vec()), INVALID
        yield prefix + "msm", (vec(p), vec()), INVALID
        yield prefix + "msm", (vec("u32:5"), vec(one)), WRONG_TYPE
        yield prefix + "msm", (vec(p), vec("u32:5")), WRONG_TYPE
        for inputs in ((0,) * group, tuple(range(1, group + 1)), (PRIME - 1,) * group):
            yield prefix + "map", (encoded(field(*inputs)),), None
        yield prefix + "map", (encoded(field(PRIME, *([0] * (group - 1)))),), INVALID
        yield prefix + "map", (encoded("00" * (element_size - 1)),), INVALID
        for message, domain in (("", "61"), ("616263", "42" * 255),
                                ("00ff" * 80, "626c733132333831")):
            yield prefix + "hash", (encoded(message), encoded(domain)), None
        for length in (0, 256):
            yield prefix + "hash", (encoded("616263"), encoded("42" * length)), INVALID

    # (0, 2) has order 3 on G1. Addition accepts curve points before subgroup validation.
    torsion = encoded(field(0, 2))
    yield "g1_on_curve", (torsion,), TRUE
    yield "g1_subgroup", (torsion,), FALSE
    yield "g1_add", (torsion, torsion), ok_bytes(field(0, PRIME - 2))
    yield "g1_mul", (torsion, typed("u256", 0)), INVALID
    yield "g1_msm", (vec(torsion), vec(typed("u256", 0))), INVALID


def pairing_cases():
    g1, g2 = GENERATORS
    p, q = encoded(g1), encoded(g2)
    p_neg = encoded(g1[:96] + field(PRIME - int(g1[96:], 16)))
    q_y_imag = int(g2[192:288], 16)
    q_y_real = int(g2[288:], 16)
    q_neg = encoded(g2[:192] + field(PRIME - q_y_imag, PRIME - q_y_real))
    infinity = encoded("40" + "00" * 95)
    yield "pairing", (vec(p), vec(q)), FALSE
    yield "pairing", (vec(infinity), vec(q)), TRUE
    yield "pairing", (vec(p, p_neg), vec(q, q)), TRUE
    yield "pairing", (vec(p, p), vec(q, q_neg)), TRUE
    yield "pairing", (vec(p, p), vec(q, q)), FALSE
    yield "pairing", (vec(), vec()), INVALID
    yield "pairing", (vec("u32:1"), vec()), INVALID
    yield "pairing", (vec("u32:1"), vec(q)), WRONG_TYPE
    yield "pairing", (vec(encoded(field(0, 2))), vec(q)), INVALID


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, required=True)
    parser.add_argument("--oracle", type=Path, required=True)
    parser.add_argument("--lean", type=Path, required=True)
    args = parser.parse_args()
    inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
    pinned = {key: inventory[key] for key in ("protocol", "host_revision")}
    cases = [*group_cases(), *pairing_cases()]
    try:
        if run_json(args.oracle, "--version") != pinned:
            raise ValueError("oracle provenance differs from the pinned host")
        imports = run_json(args.lean, "--inspect", args.wasm.resolve())["imports"]
        if {(entry["module"], entry["field"]) for entry in imports} != {
            ("c", field) for field in "456789abcdefgxy"
        }:
            raise ValueError("fixture imports differ from the BLS12-381 point operations")
        for name, values, expected in cases:
            request = ("--int256", args.wasm.resolve(), name, *values)
            native = run_json(args.oracle, *request)
            lean = run_json(args.lean, *request)
            expected_matches = native == expected if expected else native["status"] == "ok"
            if not expected_matches or lean != native:
                raise ValueError(f"{name} {values!r}: expected {expected or 'success'}, "
                                 f"native {native}, Lean {lean}")
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        detail = error.stderr if isinstance(error, subprocess.CalledProcessError) else str(error)
        parser.exit(1, f"{detail or error}\n")
    print(f"Lean and the pinned host matched {len(cases)} BLS12-381 fixture cases")


if __name__ == "__main__":
    main()
