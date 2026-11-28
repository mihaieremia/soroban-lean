#!/usr/bin/env python3
"""Compare SDK SHA-256 and Keccak-256 on the pinned host and Lean."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess

from test_int256 import Call, check_result, ok, typed
from test_vm import ROOT, run_json


BINARY = bytes.fromhex("00ff8000017f")

# Generated with RustCrypto sha3 0.10.9 Keccak256. The empty and abc
# digests are also standard Keccak-256 known-answer vectors.
KECCAK_DIGESTS = {
    "empty": "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470",
    "abc": "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45",
    "binary": "576d53e300f26ed1e70dea49565f72dcea08bc514d8962cd888995eae0550a0d",
    134: "9a8ddd9b38dce32cd7a2824ef54a53ffd786fcdd0a7df9a9a7d050a8c5558fd0",
    135: "43455c48b9d273945faf6ab9ede6ddeda24a2a860848d33db73aa5585570cfb3",
    136: "920e10b18ccd228c8cf1c03168f30ee0cd6555213b40d203bd0f4413e98b4263",
    137: "fc69756607926201f58130b4985c874b03338520155446041d3c9fe279bd09d4",
    271: "d0beaf90dc7ad6c7985a37b8fbd4686bcbc049397d6e7f493752deb3705df014",
    272: "4b915342f22900fec8bb8d77f1d31043180649dd18fb6c537b1efad1e990da29",
    273: "ba2527cb23b29b8265a5eb8c0fb37d8b0309a258e25447080e6239485764ff59",
    1024: "7ce5c0afa9b99941addeac76783ae88de0fc763de3f9efdc0193671fcae1ff08",
}
SHA_THEN_KECCAK = "9883478bdf179c5d71f46eeaedda5997ca2dcf8601b8345ee7c4a25ba48d633b"


def pattern(length):
    return bytes((index * 73 + 19) % 256 for index in range(length))


def digest_call(export, label, data, digest):
    return Call(f"{export} {label}", export, (typed("bytes", data.hex()),), ok("bytes", digest))


def cases():
    common = {"empty": b"", "abc": b"abc", "binary": BINARY}
    for label, data in common.items():
        yield digest_call("sha256", label, data, hashlib.sha256(data).hexdigest())
        yield digest_call("keccak256", label, data, KECCAK_DIGESTS[label])
    for length in (55, 56, 57, 63, 64, 65, 119, 120, 121, 127, 128, 129, 1024):
        data = pattern(length)
        yield digest_call("sha256", f"{length} bytes", data, hashlib.sha256(data).hexdigest())
    for length in (134, 135, 136, 137, 271, 272, 273, 1024):
        yield digest_call("keccak256", f"{length} bytes", pattern(length), KECCAK_DIGESTS[length])
    data = pattern(273)
    yield digest_call("sha_then_keccak", "273 bytes", data, SHA_THEN_KECCAK)
    yield digest_call("keccak_then_sha", "273 bytes", data,
                      hashlib.sha256(bytes.fromhex(KECCAK_DIGESTS[273])).hexdigest())


def check_fixture_imports(binary, wasm):
    required = {("c", "_"), ("c", "1")}
    inspected = run_json(binary, "--inspect", wasm.resolve())
    actual = {(entry["module"], entry["field"]) for entry in inspected["imports"]}
    missing = sorted(required - actual)
    if missing:
        raise ValueError(f"fixture is missing required host imports: {missing!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, required=True, help="compiled hash fixture")
    parser.add_argument("--oracle", type=Path, required=True, help="soroban-host-oracle binary")
    parser.add_argument("--lean", type=Path, required=True, help="soroban-vm binary")
    args = parser.parse_args()
    inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
    expected_version = {key: inventory[key] for key in ("protocol", "host_revision")}
    try:
        version = run_json(args.oracle, "--version")
        if version != expected_version:
            raise ValueError(f"oracle provenance differs from the pinned host: {version!r}")
        check_fixture_imports(args.lean, args.wasm)
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        parser.exit(1, f"fixture setup failed: {error}\n")

    vectors = list(cases())
    for case in vectors:
        try:
            for runner in (args.oracle, args.lean):
                check_result(runner, args.wasm, case)
        except (OSError, subprocess.SubprocessError, ValueError) as error:
            detail = error.stderr if isinstance(error, subprocess.CalledProcessError) else str(error)
            parser.exit(1, f"{case.label}: {detail or error}\n")
    print(f"Lean and the pinned host matched {len(vectors)} SDK hash cases")


if __name__ == "__main__":
    main()
