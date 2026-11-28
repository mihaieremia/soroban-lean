#!/usr/bin/env python3
"""Compare descendant contract invoker grants with the pinned Stellar host."""

import argparse
import json
from pathlib import Path
import subprocess

from test_linked_contracts import check_sequence, failure, success, val
from test_vm import ROOT, run_json


def cases():
    auth_denied = failure("Auth", "InvalidAction")
    system_error = val("error", "2/6")
    contract_error = val("error", "0/42")
    amount = val("u32", "7")

    def outcome(step, result):
        return step, {"result": result, "events": []}

    def pair(step, first, second):
        return outcome(step, success(val("vec", [first, second])))

    yield outcome("missing@callee,dep2,u32:7", auth_denied)
    yield outcome("grant@callee,dep2,symbol:leaf,u32:7,u32:7", success(amount))
    yield outcome("grant@callee,dep2,symbol:leaf,u32:7,u32:8", auth_denied)
    yield outcome("grant@callee,dep2,symbol:double,u32:7,u32:7", auth_denied)
    yield outcome("double@callee,dep2,u32:7", success(amount))
    yield outcome("project@callee,dep2,u32:7,u32:7", success(amount))
    yield outcome("project@callee,dep2,u32:7,u32:8", auth_denied)

    # The first entered child is the grant's whole window, even when the child fails.
    yield pair("twice@callee,dep2,u32:7", amount, system_error)
    yield pair("retry@callee,dep2,u32:7,callee,symbol:fail", contract_error, system_error)
    yield pair("retry@callee,dep2,u32:7,callee,symbol:unknown", system_error, system_error)
    yield pair("retry@callee,dep2,u32:7,callee,symbol:noop", val("void", ""), system_error)

    # Reserved exports and prohibited reentry fail before pushing a child frame.
    yield pair("retry@callee,dep2,u32:7,callee,symbol:__bad", system_error, amount)
    yield pair("retry@callee,dep2,u32:7,self,symbol:noop", system_error, amount)
    absent = "contract-address:" + "00" * 32
    yield pair(f"retry@callee,dep2,u32:7,{absent},symbol:noop", system_error, amount)

    # A grant opened at B survives the caught failure of C and can be used again in C.
    yield pair("innertry@callee,dep2,u32:7", contract_error, amount)

    yield outcome("tree@callee,dep2,dep3,u32:7,u32:7", success(amount))
    yield outcome("tree@callee,dep2,dep3,u32:7,u32:8", auth_denied)

    yield outcome("badgrant@void:", failure("Value", "UnexpectedType"))
    yield outcome("badgrant@vec:[]", failure("Object", "IndexBounds"))
    yield outcome('badgrant@vec:["symbol:Contract"]', failure("Object", "IndexBounds"))
    yield outcome('badgrant@vec:["symbol:Missing"]', failure("Value", "InvalidInput"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, required=True, help="compiled root.wat")
    parser.add_argument("--worker", type=Path, required=True, help="compiled worker.wat")
    parser.add_argument("--oracle", type=Path, required=True, help="soroban-host-oracle binary")
    parser.add_argument("--lean", type=Path, required=True, help="soroban-vm binary")
    args = parser.parse_args()

    inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
    pinned = {key: inventory[key] for key in ("protocol", "host_revision")}
    vectors = list(cases())
    try:
        version = run_json(args.oracle, "--version")
        if version != pinned:
            raise ValueError(f"oracle provenance differs from the pinned host: {version!r}")
        worker = args.worker.resolve()
        for runner in (args.oracle, args.lean):
            check_sequence(runner, args.root, worker, vectors,
                           options=("--dependency", worker, "--dependency", worker))
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        detail = (error.stderr or error.stdout) if isinstance(error, subprocess.CalledProcessError) else str(error)
        parser.exit(1, f"{detail or error}\n")
    print(f"Lean and the pinned host matched {len(vectors)} invoker-authorization cases")


if __name__ == "__main__":
    main()
