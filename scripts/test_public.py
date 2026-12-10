#!/usr/bin/env python3
"""Verify the core SorobanLean library, examples, and cleanliness gates."""

from pathlib import Path
import re
import shlex
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = (
    "examples/storage-update/LimitProof.lean",
    "examples/cross-contract-transfer/Proof.lean",
    "examples/vault-quote/QuoteProof.lean",
    "examples/host-arithmetic/Rounding.lean",
    "examples/map-abi/SDKProof.lean",
    "examples/vector-abi/SDKProof.lean",
    "examples/stateful-vault/VaultProof.lean",
    "examples/oz-vault-audit/OzVaultAudit.lean",
)

FORBIDDEN_REFS = re.compile(
    r"\b(SorobanLean\.Wasm|Guest[A-Z]\w*|BytesMemory|MeteredClassicAuth|hub_id|Wasmi|Trap)\b"
)
FORBIDDEN_SORRY = re.compile(r"(?m)^\s*(axiom |unsafe )|\b(sorry|admit|native_decide)\b")


def check_hygiene() -> int:
    root_imports = (ROOT / "SorobanLean.lean").read_text()
    lean_files = sorted((ROOT / "SorobanLean").rglob("*.lean"))
    for path in lean_files:
        rel = path.relative_to(ROOT).with_suffix("")
        mod = ".".join(rel.parts)
        if f"import {mod}" not in root_imports:
            print(f"error: orphan Lean module not imported by SorobanLean.lean: {mod}", file=sys.stderr)
            return 1

    for base in (ROOT / "SorobanLean", ROOT / "examples"):
        for path in sorted(base.rglob("*.lean")):
            if ".lake" in path.parts or "generated" in path.parts:
                continue
            text = path.read_text()
            m = FORBIDDEN_REFS.search(text)
            if m:
                print(f"error: forbidden Wasm/Guest/Supply reference `{m.group(0)}` in {path}", file=sys.stderr)
                return 1
            if path.name not in ("ProofAudit.lean", "Audit.lean"):
                m2 = FORBIDDEN_SORRY.search(text)
                if m2:
                    print(f"error: forbidden `{m2.group(0)}` in {path}", file=sys.stderr)
                    return 1

    tracked = subprocess.run(
        ["git", "ls-files"],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    if tracked.returncode != 0:
        print("error: git ls-files failed while checking Cargo.lock hygiene", file=sys.stderr)
        return 1
    for rel in tracked.stdout.splitlines():
        if Path(rel).name == "Cargo.lock" and (ROOT / rel).exists():
            print(f"error: unexpected committed Cargo.lock at {rel}", file=sys.stderr)
            return 1
    return 0


def main() -> int:
    if check_hygiene() != 0:
        return 1

    commands = [
        ("lake", "build"),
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
