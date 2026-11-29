#!/usr/bin/env python3
"""Audit the proof registry and check the standalone Lean examples."""

from pathlib import Path
import shlex
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = (
    "examples/production-audit/ProofAudit.lean",
    "examples/vector-abi/SDKProof.lean",
    "examples/map-abi/SDKProof.lean",
    "examples/vault-quote/QuoteProof.lean",
    "examples/cross-contract-transfer/Proof.lean",
)


def main():
    commands = [
        (sys.executable, "scripts/coverage.py", "--check"),
        ("lake", "build", "SorobanLean.Host.BudgetDispatchVectors"),
        *(("lake", "env", "lean", example) for example in EXAMPLES),
    ]
    for command in commands:
        print(shlex.join(command), flush=True)
        completed = subprocess.run(command, cwd=ROOT, check=False)
        if completed.returncode:
            return completed.returncode
    return 0


if __name__ == "__main__":
    sys.exit(main())
