#!/usr/bin/env python3
"""Compare the checked-credit fixture in Lean and the pinned Stellar host."""

import argparse
import json
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[1]
MAX_SMALL_U64 = (1 << 56) - 1
MAX_U64 = (1 << 64) - 1
CASES = (
    (0, 0),
    (19, 23),
    (MAX_SMALL_U64, 0),
    (MAX_SMALL_U64, 1),
    (MAX_SMALL_U64 + 1, 0),
    (0, MAX_SMALL_U64 + 1),
    (MAX_SMALL_U64 + 1, MAX_SMALL_U64 + 1),
    (MAX_U64, 0),
    (MAX_U64, 1),
    (MAX_U64, MAX_U64),
)


def run_json(binary, *args):
    completed = subprocess.run(
        [str(binary.resolve()), *map(str, args)],
        capture_output=True,
        check=True,
        text=True,
        timeout=30,
    )
    result = json.loads(completed.stdout)
    if not isinstance(result, dict):
        raise ValueError(f"{binary}: expected a JSON object, got {result!r}")
    return result


def check_case(oracle, lean, balance, amount):
    expected = balance + amount
    if expected <= MAX_U64:
        for name, result in (("host", oracle), ("Lean", lean)):
            if result.get("status") != "ok" or result.get("value") != str(expected):
                raise ValueError(f"{name}: expected u64 {expected}, got {result!r}")
        return
    if oracle != {"status": "error", "kind": "WasmVm", "code": "InvalidAction"}:
        raise ValueError(f"host: expected WasmVm/InvalidAction, got {oracle!r}")
    if lean.get("status") != "error" or lean.get("kind") != "unreachable":
        raise ValueError(f"Lean: expected an unreachable trap, got {lean!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, required=True, help="compiled checked-credit fixture")
    parser.add_argument("--oracle", type=Path, required=True, help="soroban-host-oracle binary")
    parser.add_argument("--lean", type=Path, required=True, help="soroban-vm binary")
    args = parser.parse_args()
    inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
    expected_version = {key: inventory[key] for key in ("protocol", "host_revision")}
    try:
        version = run_json(args.oracle, "--version")
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        parser.exit(1, f"could not read oracle provenance: {error}\n")
    if version != expected_version:
        parser.exit(1, f"oracle provenance differs from the pinned host: {version!r}\n")

    for balance, amount in CASES:
        try:
            oracle = run_json(args.oracle, args.wasm, "credit", balance, amount)
            lean = run_json(args.lean, args.wasm, "credit", balance, amount)
            check_case(oracle, lean, balance, amount)
        except (OSError, subprocess.SubprocessError, ValueError) as error:
            detail = error.stderr if isinstance(error, subprocess.CalledProcessError) else str(error)
            parser.exit(1, f"credit({balance}, {amount}): {detail}\n")
        print(f"credit({balance}, {amount}): {oracle}")
    print(f"Lean and the pinned host matched {len(CASES)} checked-credit cases")


if __name__ == "__main__":
    main()
