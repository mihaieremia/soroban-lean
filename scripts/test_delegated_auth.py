#!/usr/bin/env python3
"""Compare delegated-account authorization imports with the pinned Stellar host."""

import argparse
import json
from pathlib import Path
import subprocess

from test_vm import ROOT, run_json


def failure(kind, code):
    return {"status": "error", "kind": kind, "code": code}


SUCCESS = {"status": "ok", "type": "void", "value": ""}
DENIED = failure("Auth", "InvalidAction")
INVALID_INPUT = failure("Auth", "InvalidInput")
INVALID_CONTEXT = failure("Context", "InvalidAction")
TRAP = failure("WasmVm", "InvalidAction")

# The native require_auth boundary wraps recoverable checker errors. The Lean
# checker runner observes the same errors inside the authentication frame.
CASES = {
    "empty": (SUCCESS, None),
    "empty_tree": (SUCCESS, None),
    "leaf": (SUCCESS, None),
    "chain": (SUCCESS, None),
    "repeated": (DENIED, INVALID_INPUT),
    "undisclosed": (DENIED, INVALID_INPUT),
    "undisclosed_v2": (DENIED, INVALID_INPUT),
    "child_fail": (DENIED, TRAP),
    "reentry": (DENIED, INVALID_CONTEXT),
    "visible_outside": (INVALID_CONTEXT, None),
    "delegate_outside": (INVALID_CONTEXT, None),
    "reserved": (INVALID_CONTEXT, None),
    "classic": (SUCCESS, None),
    "classic_bad_signature": (DENIED, failure("Crypto", "InvalidInput")),
}


def run_sequence(binary, *args):
    completed = subprocess.run(
        [str(binary.resolve()), *map(str, args)],
        capture_output=True,
        check=True,
        text=True,
        timeout=60,
    )
    return json.loads(completed.stdout)


def compare(label, actual, expected):
    if actual != expected:
        raise ValueError(f"{label}: expected {expected!r}, got {actual!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, required=True, help="compiled root.wat")
    parser.add_argument("--checker", type=Path, required=True, help="compiled checker.wat")
    parser.add_argument("--oracle", type=Path, required=True, help="soroban-host-oracle binary")
    parser.add_argument("--lean", type=Path, required=True, help="soroban-vm binary")
    args = parser.parse_args()

    inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
    pinned = {key: inventory[key] for key in ("protocol", "host_revision")}
    try:
        compare("oracle provenance", run_json(args.oracle, "--version"), pinned)
        native = run_sequence(
            args.oracle, "--delegated-auth", args.root, args.checker, *CASES, "retry"
        )
        lean = run_sequence(args.lean, "--delegated-auth", args.checker, *CASES)
        compare("native sequence length", len(native), len(CASES) + 1)
        compare("Lean sequence length", len(lean), len(CASES))
        for index, (case, (outer, inner)) in enumerate(CASES.items()):
            result = dict(outer)
            if inner is not None:
                result["inner_error"] = inner
            compare(f"native {case}", native[index], {"case": case, "result": result})
            compare(f"Lean {case}", lean[index], {"result": inner or outer, "events": []})
        compare(
            "native rollback and replay",
            native[-1],
            {
                "case": "retry",
                "failure": TRAP,
                "result": SUCCESS,
                "replay": failure("Auth", "ExistingValue"),
            },
        )
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        detail = (error.stderr or error.stdout) if isinstance(error, subprocess.CalledProcessError) else str(error)
        parser.exit(1, f"{detail or error}\n")
    print(f"Lean and the pinned host matched {len(CASES)} delegated-authorization cases")
    print("The pinned host rolled back the authorization nonce and rejected its replay after success")


if __name__ == "__main__":
    main()
