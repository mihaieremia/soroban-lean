#!/usr/bin/env python3
"""Compare Protocol 30 account and contract StrKey conversion with the pinned host."""

import argparse
import base64
import binascii
import json
from pathlib import Path
import subprocess

from test_int256 import Call, check_result, ok
from test_vm import ROOT, run_json


INVALID_INPUT = {"status": "error", "kind": "Value", "code": "InvalidInput"}


def strkey(version, payload):
    prefix = bytes([version]) + payload
    checksum = binascii.crc_hqx(prefix, 0).to_bytes(2, "little")
    return base64.b32encode(prefix + checksum).rstrip(b"=")


def cases():
    for version, kind in ((48, "address"), (16, "contract-address")):
        for payload in (bytes(32), bytes(range(32)), bytes(range(255, 223, -1)), bytes([255]) * 32):
            text = strkey(version, payload)
            for input_type in ("string", "bytes"):
                yield Call(f"{kind} from {input_type} {payload.hex()}", f"from_{input_type}",
                           (f"{input_type}:{text.hex()}",), ok(kind, payload.hex()))
            yield Call(f"{kind} round trip {payload.hex()}", "roundtrip",
                       (f"string:{text.hex()}",), ok("string", text.hex()))

    valid = strkey(48, bytes(32))
    invalid = (
        ("empty", b""),
        ("short length", valid[:-1]),
        ("long length", valid + b"A"),
        ("invalid ASCII digit", valid[:-1] + b"0"),
        ("invalid UTF-8", valid[:-1] + b"\xff"),
        ("noncanonical lowercase", valid.lower()),
        ("bad checksum", valid[:-1] + (b"A" if valid[-1:] != b"A" else b"B")),
        ("unsupported version with correct checksum", strkey(24, bytes(32))),
        ("muxed account", strkey(96, bytes(40))),
    )
    for label, value in invalid:
        for input_type in ("string", "bytes"):
            yield Call(f"{label} as {input_type}", f"from_{input_type}",
                       (f"{input_type}:{value.hex()}",), INVALID_INPUT)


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
        actual = {(entry["module"], entry["field"]) for entry in imports}
        required = {"host:strkey_to_address", "host:address_to_strkey"}
        for target in inventory["targets"]:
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
    print(f"Lean and the pinned host matched {len(vectors)} SDK StrKey cases")


if __name__ == "__main__":
    main()
