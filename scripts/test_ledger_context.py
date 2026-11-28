#!/usr/bin/env python3
"""Compare SDK ledger context getters on the pinned host and Lean."""

import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess

from test_int256 import ok
from test_vm import MAX_SMALL_U64, MAX_U64, ROOT, run_json


EXPORTS = (
    "protocol", "sequence", "timestamp", "network_id", "contract_address",
    "max_live_until", "max_ttl",
)
REQUIRED_IMPORTS = {("x", field) for field in ("2", "3", "4", "6", "7", "8")}
MAX_U32 = (1 << 32) - 1
MIXED_NETWORK = bytes(range(32))
CASES = (
    ("default test ledger", 0, 0, 6_312_000, bytes(32)),
    ("nondefault ledger fields", 1_234_567, 1_700_000_000, 22, MIXED_NETWORK),
    ("one ledger including current", 11, MAX_SMALL_U64, 1, bytes([255]) * 32),
    ("saturating zero TTL", 11, MAX_SMALL_U64 + 1, 0, MIXED_NETWORK),
    ("live-until at u32 maximum", MAX_U32 - 31, MAX_U64, 32, MIXED_NETWORK),
    ("live-until arithmetic overflow", MAX_U32 - 31, MAX_U64, 33, MIXED_NETWORK),
    ("maximum sequence", MAX_U32, 1, 0, MIXED_NETWORK[::-1]),
    ("maximum configured TTL", 0, 1, MAX_U32, MIXED_NETWORK[::-1]),
)
INTERNAL_ERROR = {"status": "error", "kind": "Context", "code": "InternalError"}


def fixture_contract_id(network_id):
    # XDR HashIDPreimage::ContractId(NetworkID, FromAddress(Account(Ed25519), Salt)).
    # The fixture deploys from the 32-byte 0x01 key with an all-zero salt.
    envelope = struct.pack(">I", 8)
    discriminants = struct.pack(">III", 0, 0, 0)
    return hashlib.sha256(
        envelope + network_id + discriminants + bytes([1]) * 32 + bytes(32)
    ).hexdigest()


def check_fixture_imports(binary, wasm):
    inspected = run_json(binary, "--inspect", wasm.resolve())
    actual = {(entry["module"], entry["field"]) for entry in inspected["imports"]}
    missing = sorted(REQUIRED_IMPORTS - actual)
    if missing:
        names = ", ".join(f"{module}:{field}" for module, field in missing)
        raise ValueError(f"fixture is missing required host imports: {names}")


def check_context(binary, wasm, protocol, sequence, timestamp, max_entry_ttl, network_id):
    contract_id = fixture_contract_id(network_id)
    max_live_until = sequence + max(max_entry_ttl - 1, 0)
    expected = [
        ok("u32", protocol),
        ok("u32", sequence),
        ok("u64", timestamp),
        ok("bytes", network_id.hex()),
        ok("contract-address", contract_id),
    ]
    if max_live_until <= MAX_U32:
        expected.extend((ok("u32", max_live_until), ok("u32", max_live_until - sequence)))
    else:
        expected.extend((INTERNAL_ERROR, INTERNAL_ERROR))

    cmd = [
        str(binary.resolve()), "--ledger-context", str(sequence), str(timestamp),
        str(max_entry_ttl), network_id.hex(), contract_id, str(wasm.resolve()), *EXPORTS,
    ]
    completed = subprocess.run(cmd, capture_output=True, check=True, text=True, timeout=30)
    actual = json.loads(completed.stdout)
    if not isinstance(actual, list) or len(actual) != len(expected):
        raise ValueError(f"{binary}: expected {len(expected)} invocation results, got {actual!r}")
    for export, result, wanted in zip(EXPORTS, actual, expected):
        if result != wanted:
            raise ValueError(f"{binary} / {export}: expected {wanted!r}, got {result!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, required=True, help="compiled ledger-context fixture")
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

    for label, *fields in CASES:
        try:
            for binary in (args.oracle, args.lean):
                check_context(binary, args.wasm, pinned["protocol"], *fields)
        except (OSError, subprocess.SubprocessError, ValueError) as error:
            detail = error.stderr if isinstance(error, subprocess.CalledProcessError) else str(error)
            parser.exit(1, f"{label}: {detail or error}\n")
    print(f"Lean and the pinned host matched {len(CASES) * len(EXPORTS)} SDK ledger context cases")


if __name__ == "__main__":
    main()
