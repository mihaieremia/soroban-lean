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
    args = parser.parse_args()
    return subprocess.run([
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
    ]).returncode


if __name__ == "__main__":
    sys.exit(main())
