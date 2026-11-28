#!/usr/bin/env python3
"""Compare ordered public events and transaction rollback on the pinned host and Lean."""

import argparse
import json
from pathlib import Path
import subprocess

from test_int256 import VOID, ok
from test_ledger_context import fixture_contract_id
from test_vm import ROOT, run_json


CONTRACT_ID = fixture_contract_id(bytes(32))
CONTRACT_ERROR = {"status": "error", "kind": "Contract", "code": 17}
WASM_TRAP = {"status": "error", "kind": "WasmVm", "code": "InvalidAction"}


def value(kind, payload):
    return {"type": kind, "value": payload}


def event(topics, data):
    return {"type": "contract", "contract_id": CONTRACT_ID, "topics": topics, "data": data}


def pair(number):
    return [
        event([value("symbol", "first"), value("u64", str(number))],
              value("vec", [value("u64", str(number)), value("u64", str(number + 1))])),
        event([value("symbol", "second"), value("bool", "true")],
              value("map", [[value("symbol", "total"), value("u64", str(number))]])),
    ]


def cases():
    # Run all steps on the same host to detect leaks into later invocations.
    yield "emit_pair:7", ok("u64", 7), pair(7)
    yield "fail_after_emit:", CONTRACT_ERROR, []
    yield "no_events:8", ok("u64", 8), []
    yield "trap_after_emit:", WASM_TRAP, []
    yield "diagnostic:", VOID, []
    yield "emit_then_log:9", ok("u64", 9), pair(9)
    yield "varied_topics:", VOID, [
        event([
            value("symbol", "mixed"),
            value("vec", [value("u32", "11"), value("u32", "12")]),
            value("map", [[value("symbol", "item"), value("u32", "13")]]),
            value("bytes", "8f" * 33),
            value("bool", "false"),
        ], value("void", "")),
        event([], value("u32", "14")),
    ]


def check_sequence(runner, wasm, vectors):
    output = subprocess.run(
        [str(runner.resolve()), "--events", str(wasm.resolve()), *(step for step, _, _ in vectors)],
        capture_output=True,
        check=True,
        text=True,
        timeout=30,
    )
    actual = json.loads(output.stdout)
    if not isinstance(actual, list) or len(actual) != len(vectors):
        raise ValueError(f"{runner}: expected {len(vectors)} results, got {actual!r}")
    for (step, result, events), observed in zip(vectors, actual):
        expected = {"result": result, "events": events}
        if observed != expected:
            raise ValueError(f"{runner} {step}: expected {expected!r}, got {observed!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, required=True, help="compiled contract-events fixture")
    parser.add_argument("--oracle", type=Path, required=True, help="soroban-host-oracle binary")
    parser.add_argument("--lean", type=Path, required=True, help="soroban-vm binary")
    args = parser.parse_args()
    inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
    expected_version = {key: inventory[key] for key in ("protocol", "host_revision")}
    vectors = list(cases())
    try:
        version = run_json(args.oracle, "--version")
        if version != expected_version:
            raise ValueError(f"oracle provenance differs from the pinned host: {version!r}")
        required = {"host:contract_event", "host:log_from_linear_memory"}
        imports = run_json(args.lean, "--inspect", args.wasm.resolve())["imports"]
        actual = {(entry["module"], entry["field"]) for entry in imports}
        for target in inventory["targets"]:
            if target["id"] in required and tuple(target["import"]) not in actual:
                raise ValueError(f"fixture does not import {target['id']}")
        for runner in (args.oracle, args.lean):
            check_sequence(runner, args.wasm, vectors)
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        detail = error.stderr if isinstance(error, subprocess.CalledProcessError) else str(error)
        parser.exit(1, f"{detail or error}\n")
    print(f"Lean and the pinned host matched {len(vectors)} SDK contract-event cases")


if __name__ == "__main__":
    main()
