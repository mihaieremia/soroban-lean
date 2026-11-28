#!/usr/bin/env python3
"""Reproduce the SDK vault and token Wasm and run their linked Lean audit."""

import argparse
from pathlib import Path
import subprocess
import sys


FIXTURE = Path(__file__).resolve().parent
ROOT = FIXTURE.parents[1]


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--aeneas-home", type=Path, help="check the Rust receipt against both Wasm artifacts")
    parser.add_argument("--reuse-lean-from", type=Path, help="trusted local audit package with compiled Lean modules")
    args = parser.parse_args()
    command = [
        sys.executable, str(ROOT / "scripts/prove_sdk_wasm.py"),
        "--workspace", str(FIXTURE), "--rust-toolchain", "1.95.0",
        "--source", "token/Cargo.toml", "--source", "token/src",
        "--source", "vault/Cargo.toml", "--source", "vault/src",
        "--source", "WasmProof.lean",
        "--artifact", "proof_sdk_vault.wasm", "--linked-artifact", "Token=proof_sdk_token.wasm",
        "--output", str(args.output), "--name", "SdkTokenVault",
        "--proof", str(FIXTURE / "WasmProof.lean"),
        "--theorem", "SdkTokenVault.deposit_and_rollback",
        "--theorem", "SdkTokenVault.deposit_amounts",
        "--theorem", "SdkTokenVault.deposit_rollbacks",
        "--theorem", "SdkTokenVault.receipt_overflow_rolls_back",
    ]
    if args.reuse_lean_from:
        command.extend(["--reuse-lean-from", str(args.reuse_lean_from)])
    if args.aeneas_home:
        command.extend([
            "--aeneas-home", str(args.aeneas_home),
            "--extract-manifest", "vault/Cargo.toml",
            "--rust-root", "proof_sdk_vault::receipt_total",
            "--wasm-bridge", str(FIXTURE / "WasmBridge.lean"),
            "--wasm-bridge-theorem", "SdkTokenVault.WasmBridge.deposit_receipt_matches_source",
            "--wasm-bridge-theorem", "SdkTokenVault.WasmBridge.receipt_overflow_matches_source",
        ])
    return subprocess.run(command).returncode


if __name__ == "__main__":
    sys.exit(main())
