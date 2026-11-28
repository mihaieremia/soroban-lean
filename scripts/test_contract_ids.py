#!/usr/bin/env python3
"""Compare SDK contract ID derivation on the pinned host and Lean."""

import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess

from test_int256 import ok
from test_ledger_context import fixture_contract_id
from test_vm import ROOT, run_json


VALID_EXPORTS = ("from_account", "from_contract", "asset_native", "asset_credit4", "asset_credit12")
INVALID_INPUT = {"status": "error", "kind": "Value", "code": "InvalidInput"}
EXPECTED_ERRORS = {
    "asset_bad_arm": INVALID_INPUT,
    "asset_bad_pubkey": INVALID_INPUT,
    "asset_truncated": {"status": "error", "kind": "Context", "code": "ExceededLimit"},
    "asset_trailing": INVALID_INPUT,
}
EXPORTS = (*VALID_EXPORTS, *EXPECTED_ERRORS)
REQUIRED_IMPORTS = {("l", "a"), ("l", "b")}
NETWORKS = (
    ("public", hashlib.sha256(b"Public Global Stellar Network ; September 2015").digest()),
    ("testnet", hashlib.sha256(b"Test SDF Network ; September 2015").digest()),
    ("zero network", bytes(32)),
    ("ascending network", bytes(range(32))),
)


def discriminants(*words):
    return struct.pack(">" + "I" * len(words), *words)


def expected_ids(network, registered_id):
    # ENVELOPE_TYPE_CONTRACT_ID (8), NetworkID, then ContractIDPreimage.
    envelope = discriminants(8) + network
    # FromAddress (0) with Account (0) / Ed25519 (0), or Contract (1).
    account = discriminants(0, 0, 0) + bytes(range(32)) + bytes(32)
    contract = discriminants(0, 1) + bytes.fromhex(registered_id) + bytes(range(255, 223, -1))
    # FromAsset (1), then the Asset union. Credit arms carry an Ed25519 issuer.
    native = discriminants(1, 0)
    credit4 = discriminants(1, 1) + b"USD\0" + discriminants(0) + bytes([0x42]) * 32
    credit12 = discriminants(1, 2) + b"TWELVEASSET1" + discriminants(0) + bytes(range(31, -1, -1))
    return [
        ok("contract-address", hashlib.sha256(envelope + preimage).hexdigest())
        for preimage in (account, contract, native, credit4, credit12)
    ]


def check_fixture_imports(binary, wasm):
    inspected = run_json(binary, "--inspect", wasm.resolve())
    actual = {(entry["module"], entry["field"]) for entry in inspected["imports"]}
    missing = sorted(REQUIRED_IMPORTS - actual)
    if missing:
        raise ValueError(f"fixture is missing required host imports: {missing!r}")


def check_context(binary, wasm, network):
    registered_id = fixture_contract_id(network)
    expected = expected_ids(network, registered_id) + list(EXPECTED_ERRORS.values())
    command = [
        str(binary.resolve()), "--ledger-context", "19", "1700000000", "22",
        network.hex(), registered_id, str(wasm.resolve()), *EXPORTS,
    ]
    completed = subprocess.run(command, capture_output=True, check=True, text=True, timeout=30)
    actual = json.loads(completed.stdout)
    if not isinstance(actual, list) or len(actual) != len(expected):
        raise ValueError(f"{binary}: expected {len(expected)} invocation results, got {actual!r}")
    for export, result, wanted in zip(EXPORTS, actual, expected):
        if result != wanted:
            raise ValueError(f"{binary} / {export}: expected {wanted!r}, got {result!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, required=True, help="compiled contract-ids fixture")
    parser.add_argument("--oracle", type=Path, required=True, help="soroban-host-oracle binary")
    parser.add_argument("--lean", type=Path, required=True, help="soroban-vm binary")
    args = parser.parse_args()

    try:
        inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
        pinned = {key: inventory[key] for key in ("protocol", "host_revision")}
        version = run_json(args.oracle, "--version")
        if version != pinned:
            raise ValueError(f"oracle provenance differs from the pinned host: {version!r}")
        check_fixture_imports(args.lean, args.wasm)
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        parser.exit(1, f"fixture setup failed: {error}\n")

    for label, network in NETWORKS:
        try:
            for binary in (args.oracle, args.lean):
                check_context(binary, args.wasm, network)
        except (OSError, subprocess.SubprocessError, ValueError) as error:
            detail = error.stderr if isinstance(error, subprocess.CalledProcessError) else str(error)
            parser.exit(1, f"{label}: {detail or error}\n")
    try:
        network = bytes(32)
        expected = expected_ids(network, fixture_contract_id(network)) + list(EXPECTED_ERRORS.values())
        for binary in (args.oracle, args.lean):
            for export, wanted in zip(EXPORTS, expected):
                result = run_json(binary, "--int256", args.wasm.resolve(), export)
                if result != wanted:
                    raise ValueError(f"{binary} / {export}: expected {wanted!r}, got {result!r}")
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        detail = error.stderr if isinstance(error, subprocess.CalledProcessError) else str(error)
        parser.exit(1, f"default ledger: {detail or error}\n")
    count = (len(NETWORKS) + 1) * len(EXPORTS)
    print(f"Lean and the pinned host matched {count} SDK contract ID cases")


if __name__ == "__main__":
    main()
