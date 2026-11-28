#!/usr/bin/env python3
"""Compare Protocol 30 ML-DSA verification with the pinned host."""

import argparse
import json
from pathlib import Path
import subprocess

from test_int256 import Call, VOID, check_result
from test_linked_contracts import failure
from test_vm import ROOT, run_json


VARIANTS = {
    # FIPS 204 λ/4, ℓ, encoded z coefficient bits, ω.
    "44": (32, 4, 18, 80),
    "65": (48, 5, 20, 55),
    "87": (64, 7, 20, 75),
}


def call(label, variant, expected, *args):
    return Call(f"ML-DSA-{variant} {label}", f"mldsa{variant}",
                tuple(f"bytes:{arg.hex()}" for arg in args), expected)


def cases():
    invalid = failure("Crypto", "InvalidInput")
    fixtures = ROOT / "examples" / "mldsa-abi" / "acvp-pure-valid.json"
    for vector in json.loads(fixtures.read_text()):
        variant = vector["variant"]
        key, message, signature, context = (
            bytes.fromhex(vector[name]) for name in ("pk", "message", "signature", "context")
        )
        yield call(f"ACVP test {vector['tcId']}", variant, VOID, key, message, signature, context)
        yield call("wrong key length", variant, invalid, key[:-1], message, signature, context)
        yield call("wrong signature length", variant, invalid, key, message, signature[:-1], context)
        yield call("wrong message", variant, invalid, key, message + b"\x00", signature, context)
        yield call("wrong context", variant, invalid, key, message, signature, context + b"\x00")
        yield call("oversized context", variant, invalid, key, message, signature, bytes(256))
        challenge, l, z_bits, omega = VARIANTS[variant]
        cuts = challenge + l * 32 * z_bits + omega
        malformed_hint = signature[:cuts] + bytes([omega + 1]) + signature[cuts + 1:]
        yield call("invalid hint cut", variant, invalid, key, message, malformed_hint, context)
        malformed_z = signature[:challenge] + bytes(2) + bytes([signature[challenge + 2] & (
            0xff << (z_bits % 8))]) + signature[challenge + 3:]
        yield call("out-of-bound z", variant, invalid, key, message, malformed_z, context)
        yield Call(f"ML-DSA-{variant} byte-object checks precede key length",
                   f"mldsa{variant}", ("bytes:00", "u32:1", "bytes:", "bytes:"),
                   failure("Value", "InvalidInput"))


def acvp_cases(projection):
    for group in json.loads(projection.read_text())["testGroups"]:
        if group["signatureInterface"] != "external" or group["preHash"] != "pure":
            continue
        variant = group["parameterSet"].split("-")[-1]
        for vector in group["tests"]:
            expected = VOID if vector["testPassed"] else failure("Crypto", "InvalidInput")
            yield call(f"ACVP test {vector['tcId']}", variant, expected,
                       *(bytes.fromhex(vector[name])
                         for name in ("pk", "message", "signature", "context")))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, required=True)
    parser.add_argument("--oracle", type=Path, required=True)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--acvp", type=Path, help="Optional NIST ACVP sigVer internalProjection.json")
    args = parser.parse_args()
    inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
    pinned = {key: inventory[key] for key in ("protocol", "host_revision")}
    vectors = list(cases())
    if args.acvp is not None:
        vectors.extend(acvp_cases(args.acvp))
    try:
        if run_json(args.oracle, "--version") != pinned:
            raise ValueError("oracle provenance differs from the pinned host")
        imports = run_json(args.lean, "--inspect", args.wasm.resolve())["imports"]
        if {(entry["module"], entry["field"]) for entry in imports} != {
            ("c", "A"), ("c", "B"), ("c", "C")
        }:
            raise ValueError("the fixture imports differ from the expected guest operations")
        for case in vectors:
            for runner in (args.oracle, args.lean):
                try:
                    check_result(runner, args.wasm, case)
                except ValueError as error:
                    raise ValueError(f"{case.label}: {error}") from error
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        detail = error.stderr if isinstance(error, subprocess.CalledProcessError) else str(error)
        parser.exit(1, f"{detail or error}\n")
    print(f"Lean and the pinned host matched {len(vectors)} ML-DSA verification cases")


if __name__ == "__main__":
    main()
