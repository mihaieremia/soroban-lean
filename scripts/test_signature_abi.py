#!/usr/bin/env python3
"""Compare Ed25519, secp256k1 recovery, and secp256r1 verification with the pinned host."""

import argparse
import json
from pathlib import Path
import subprocess

from test_int256 import Call, VOID, check_result, ok
from test_linked_contracts import failure
from test_vm import ROOT, run_json


# RFC 8032, section 7.1, test 1.
ED_KEY = bytes.fromhex("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a")
ED_SIGNATURE = bytes.fromhex(
    "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155"
    "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
)
ED_ORDER = 2**252 + 27742317777372353535851937790883648493
# OpenSSL Ed25519 signatures of bytes(range(n)) under that RFC test key.
ED_PADDING = {
    47: "583a36e0b0e280436653ae57f484231c4e0ef05ff528a70f28e7373ad4d59155e"
        "c06fc84b2b4d228067a2d6738763c1c2dcb1ad56ae2196ff311defbefcc3405",
    48: "13f4d44a2600865533e767033a0a32f3e85c81a8378e09d4c83cd6b36bf44f6b5"
        "0ae77cb7447ba0edef0d59b8e8e61c9e0a483ba58d2499a3391605133bdd404",
    49: "db65f685e349a5baf0a74609f30196d67654ebb6b70d6400147c7a67f5dffb598"
        "0cfb899f49992215b67aee99e98869771f72cd9863438dded93f37ac77d5601",
    193: "53da26b100897953658bca1e38a18d6f1ec1e6382e62556e85b9b4a4620f0398b"
         "89dca52452c90a43a4846d54e1b87ead4f3d0ca1e7e22dc4edb9770bfc1e10a",
}

# The pinned host's crypto.rs tests use these Ethereum and NIST vectors.
K1_DIGEST = bytes.fromhex("ce0677bb30baa8cf067c88db9811f4333d131bf8bcf12fe7065d211dce971008")
K1_SIG = bytes.fromhex(
    "90f27b8b488db00b00606796d2987f6a5f59ae62ea05effe84fef5b8b0e549984"
    "a691139ad57a3f0b906637673aa2f63d1f55cb1a69199d4009eea23ceaddc93"
)
K1_KEY = (
    "04e32df42865e97135acfb65f3bae71bdc86f4d49150ad6a440b6f15878109880a0"
    "a2b2667f7e725ceea70c673093bf67663e0312623c8e091b13cf2c0f11ef652"
)
K1_ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
R1_KEY = bytes.fromhex(
    "04e424dc61d4bb3cb7ef4344a7f8957a0c5134e16f7a67c074f82e6e12f49abf3"
    "c970eed7aa2bc48651545949de1dddaf0127e5965ac85d1243d6f60e7dfaee927"
)
R1_DIGEST = bytes.fromhex("d1b8ef21eb4182ee270638061063a3f3c16c114e33937f69fb232cc833965a94")
R1_SIG = bytes.fromhex(
    "bf96b99aa49c705c910be33142017c642ff540c76349b9dab72f981fd9347f4f17c"
    "55095819089c2e03b9cd415abdf12444e323075d98f31920b9e0f57ec871c"
)
R1_ORDER = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551


def call(label, export, expected, *args):
    encoded = tuple(f"bytes:{arg.hex()}" if isinstance(arg, bytes) else f"u32:{arg}" for arg in args)
    return Call(label, export, encoded, expected)


def flip_first_byte(data):
    return bytes([data[0] ^ 1]) + data[1:]


def high_s(signature, order):
    negated = order - int.from_bytes(signature[32:], "big")
    return signature[:32] + negated.to_bytes(32, "big")


def cases():
    bad = failure("Crypto", "InvalidInput")
    size = failure("Object", "UnexpectedSize")
    identity = b"\x01" + bytes(31)

    yield call("dummy host function", "dummy", VOID)
    yield call("RFC 8032 verification", "ed25519", VOID, ED_KEY, b"", ED_SIGNATURE)
    for length, signature in ED_PADDING.items():
        yield call(f"SHA-512 padding at {length} bytes", "ed25519", VOID,
                   ED_KEY, bytes(range(length)), bytes.fromhex(signature))
    yield call("changed message", "ed25519", bad, ED_KEY, b"\x01", ED_SIGNATURE)
    yield call("changed R", "ed25519", bad, ED_KEY, b"", flip_first_byte(ED_SIGNATURE))
    yield call("small-order key", "ed25519", bad, identity, b"", ED_SIGNATURE)
    yield call("small-order R", "ed25519", bad, ED_KEY, b"", identity + ED_SIGNATURE[32:])
    yield call("noncanonical S", "ed25519", bad, ED_KEY, b"",
               ED_SIGNATURE[:32] + ED_ORDER.to_bytes(32, "little"))
    yield call("short signature", "ed25519", size, ED_KEY, b"", ED_SIGNATURE[:-1])
    yield call("bad key precedes signature size", "ed25519", bad, ED_KEY[:-1], b"", b"")
    yield Call("typed arguments checked before key parsing", "ed25519",
               ("bytes:00", "u32:1", "bytes:"), failure("Value", "InvalidInput"))

    yield call("known secp256k1 recovery", "secp256k1", ok("bytes", K1_KEY), K1_DIGEST, K1_SIG, 1)
    x_overflow_results = {
        2: ("04d878d6700f0869c4cf19977d6c3892fe7f6f4e62ee72128db905785f0612ec946"
            "0455c3ed7d0b1e2e9bd90fcf96f42889d434957597bdb15c4019952ea84d391"),
        3: ("043f30b10998538b3d249819893d27d6579a4ab91c003ad981b20633aa0adaf5a0da"
            "6619cc45c22935b485b0e82eb71829534fcf45bf23b7f3d3629db2f30b2e5b"),
    }
    for recovery_id, expected in x_overflow_results.items():
        yield call(f"recovery ID {recovery_id} with x = r + n", "secp256k1", ok("bytes", expected),
                   (1).to_bytes(32, "big"), (2).to_bytes(32, "big") * 2, recovery_id)
    yield call("recovery ID outside 0-3", "secp256k1", bad, K1_DIGEST, K1_SIG, 4)
    yield call("short recovery digest", "secp256k1", size, K1_DIGEST[:-1], K1_SIG, 1)
    yield call("high-S recovery signature", "secp256k1", bad, K1_DIGEST, high_s(K1_SIG, K1_ORDER), 1)
    yield call("bad recovery signature precedes digest size", "secp256k1", bad, b"", b"", 1)

    yield call("known secp256r1 verification", "secp256r1", VOID, R1_KEY, R1_DIGEST, R1_SIG)
    yield call("changed verification digest", "secp256r1", bad, R1_KEY, flip_first_byte(R1_DIGEST), R1_SIG)
    yield call("short verification digest", "secp256r1", size, R1_KEY, R1_DIGEST[:-1], R1_SIG)
    yield call("high-S verification signature", "secp256r1", bad,
               R1_KEY, R1_DIGEST, high_s(R1_SIG, R1_ORDER))
    compressed = bytes([2 | (R1_KEY[-1] & 1)]) + R1_KEY[1:33]
    yield call("compressed secp256r1 key", "secp256r1", bad, compressed, R1_DIGEST, R1_SIG)
    yield call("bad verification signature precedes digest size", "secp256r1", bad, R1_KEY, b"", b"")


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
            ("c", "0"), ("c", "2"), ("c", "3"), ("t", "_")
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
    print(f"Lean and the pinned host matched {len(vectors)} signature and dummy-import cases")


if __name__ == "__main__":
    main()
