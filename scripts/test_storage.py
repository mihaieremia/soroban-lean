#!/usr/bin/env python3
"""Compare storage and TTL changes through compiled Wasm on the pinned host and Lean."""

import argparse
from dataclasses import dataclass
from enum import Enum
import json
from pathlib import Path
import subprocess

from test_vm import MAX_U64, ROOT, run_json


PERSISTENT = 0
TEMPORARY = 1
INSTANCE = 2
ABI_TEMPORARY = 0
ABI_PERSISTENT = 1
OBJECT_KEY = 1 << 56
OTHER_KEY = 17
TEMPORARY_INITIAL_TTL = 15
PERSISTENT_INITIAL_TTL = 4095
MAX_LIVE_UNTIL = 6311999


class Fault(Enum):
    PANIC = "panic"
    MISSING_TTL = "missing TTL"


@dataclass(frozen=True)
class Call:
    export: str
    args: tuple[int, ...]
    expected: int | Fault

    def wire(self):
        return f"{self.export}:{','.join(map(str, self.args))}"


def crud_calls():
    k = OBJECT_KEY
    return (
        Call("has", (PERSISTENT, k), 0),
        Call("get", (PERSISTENT, k), 0),
        Call("put", (PERSISTENT, k, MAX_U64), MAX_U64),
        Call("put", (TEMPORARY, k, 12), 12),
        Call("put", (INSTANCE, k, 13), 13),
        Call("put", (PERSISTENT, OTHER_KEY, 0), 0),
        Call("has", (PERSISTENT, OTHER_KEY), 1),
        Call("get", (PERSISTENT, OTHER_KEY), 0),
        Call("get", (PERSISTENT, k), MAX_U64),
        Call("get", (TEMPORARY, k), 12),
        Call("get", (INSTANCE, k), 13),
        Call("put", (INSTANCE, k, 111), 111),
        Call("get", (INSTANCE, k), 111),
        Call("remove", (PERSISTENT, k), 0),
        Call("has", (PERSISTENT, k), 0),
        Call("has", (PERSISTENT, OTHER_KEY), 1),
        Call("get", (TEMPORARY, k), 12),
        Call("get", (INSTANCE, k), 111),
        Call("remove", (TEMPORARY, k), 0),
        Call("has", (TEMPORARY, k), 0),
        Call("get", (INSTANCE, k), 111),
        Call("remove", (INSTANCE, k), 0),
        Call("has", (INSTANCE, k), 0),
    )


def ttl_calls():
    k = OBJECT_KEY
    return (
        Call("@ttl", (ABI_PERSISTENT, k), Fault.MISSING_TTL),
        Call("put", (PERSISTENT, k, 7), 7),
        Call("@ttl", (ABI_PERSISTENT, k), PERSISTENT_INITIAL_TTL),
        Call("@ttl", (ABI_TEMPORARY, k), Fault.MISSING_TTL),
        Call("put", (PERSISTENT, k, 9), 9),
        Call("@ttl", (ABI_PERSISTENT, k), PERSISTENT_INITIAL_TTL),
        Call("extend", (PERSISTENT, k, PERSISTENT_INITIAL_TTL - 1, 5000), 0),
        Call("@ttl", (ABI_PERSISTENT, k), PERSISTENT_INITIAL_TTL),
        Call("extend", (PERSISTENT, k, PERSISTENT_INITIAL_TTL, 5000), 0),
        Call("@ttl", (ABI_PERSISTENT, k), 5000),
        Call("extend_limited", (k, 5020, 1, 7), 0),
        Call("@ttl", (ABI_PERSISTENT, k), 5007),
        Call("extend_limited", (k, 5012, 10, 20), 0),
        Call("@ttl", (ABI_PERSISTENT, k), 5007),
        Call("extend", (PERSISTENT, k, 5007, MAX_LIVE_UNTIL + 1), 0),
        Call("@ttl", (ABI_PERSISTENT, k), MAX_LIVE_UNTIL),
        Call("get", (PERSISTENT, k), 9),
        Call("put", (TEMPORARY, k, 8), 8),
        Call("@ttl", (ABI_TEMPORARY, k), TEMPORARY_INITIAL_TTL),
        Call("extend", (TEMPORARY, k, TEMPORARY_INITIAL_TTL - 1, 100), 0),
        Call("@ttl", (ABI_TEMPORARY, k), TEMPORARY_INITIAL_TTL),
        Call("extend", (TEMPORARY, k, TEMPORARY_INITIAL_TTL, 100), 0),
        Call("@ttl", (ABI_TEMPORARY, k), 100),
        Call("@ttl", (ABI_PERSISTENT, k), MAX_LIVE_UNTIL),
        Call("remove", (TEMPORARY, k), 0),
        Call("@ttl", (ABI_TEMPORARY, k), Fault.MISSING_TTL),
        Call("@ttl", (ABI_PERSISTENT, k), MAX_LIVE_UNTIL),
    )


def rollback_calls():
    k = OBJECT_KEY
    kinds = (PERSISTENT, TEMPORARY, INSTANCE)
    calls = [Call("put", (kind, k, 11 + kind), 11 + kind) for kind in kinds]
    for kind in kinds:
        calls.extend((
            Call("put_then_panic", (kind, k, MAX_U64), Fault.PANIC),
            Call("put_then_panic", (kind, OTHER_KEY, 5), Fault.PANIC),
            Call("has", (kind, OTHER_KEY), 0),
        ))
        calls.extend(Call("get", (probe, k), 11 + probe) for probe in kinds)
    calls.extend((
        Call("@ttl", (ABI_PERSISTENT, k), PERSISTENT_INITIAL_TTL),
        Call("@ttl", (ABI_TEMPORARY, k), TEMPORARY_INITIAL_TTL),
        Call("@ttl", (ABI_PERSISTENT, OTHER_KEY), Fault.MISSING_TTL),
        Call("@ttl", (ABI_TEMPORARY, OTHER_KEY), Fault.MISSING_TTL),
    ))
    return calls


def run_sequence(binary, wasm, calls):
    args = [str(binary.resolve()), "--sequence", str(wasm.resolve())]
    args.extend(call.wire() for call in calls)
    completed = subprocess.run(args, capture_output=True, check=True, text=True, timeout=30)
    results = json.loads(completed.stdout)
    if not isinstance(results, list) or len(results) != len(calls):
        raise ValueError(f"{binary}: expected {len(calls)} invocation results, got {results!r}")
    if not all(isinstance(result, dict) for result in results):
        raise ValueError(f"{binary}: expected invocation result objects, got {results!r}")
    return results


def assert_fields(result, expected, runner):
    if not all(result.get(key) == value for key, value in expected.items()):
        raise ValueError(f"{runner}: expected {expected!r}, got {result!r}")


def check_call(call, host, lean):
    if call.expected is Fault.PANIC:
        assert_fields(
            host, {"status": "error", "kind": "WasmVm", "code": "InvalidAction"}, "host"
        )
        assert_fields(lean, {"status": "error", "kind": "unreachable"}, "Lean")
    elif call.expected is Fault.MISSING_TTL:
        missing = {"status": "error", "kind": "Storage", "code": "MissingValue"}
        assert_fields(host, missing, "host")
        assert_fields(lean, missing, "Lean")
    else:
        result = {"status": "ok", "value": str(call.expected)}
        assert_fields(host, result, "host")
        assert_fields(lean, result, "Lean")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, required=True, help="compiled storage-ledger fixture")
    parser.add_argument("--oracle", type=Path, required=True, help="soroban-host-oracle binary")
    parser.add_argument("--lean", type=Path, required=True, help="soroban-vm binary")
    args = parser.parse_args()
    inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
    expected_version = {key: inventory[key] for key in ("protocol", "host_revision")}
    expected_storage_context = {
        "ledger_sequence": 0,
        "temporary_min_live_until": TEMPORARY_INITIAL_TTL,
        "persistent_min_live_until": PERSISTENT_INITIAL_TTL,
        "max_live_until": MAX_LIVE_UNTIL,
    }
    try:
        assert_fields(run_json(args.oracle, "--version"), expected_version, "host")
        assert_fields(run_json(args.oracle, "--storage-context"), expected_storage_context, "host")
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        parser.exit(1, f"could not verify oracle context: {error}\n")

    cases = (
        ("CRUD and isolation", crud_calls()),
        ("Per-key TTL", ttl_calls()),
        ("Rollback", rollback_calls()),
    )
    total = 0
    for label, calls in cases:
        try:
            host = run_sequence(args.oracle, args.wasm, calls)
            lean = run_sequence(args.lean, args.wasm, calls)
        except (OSError, subprocess.SubprocessError, ValueError) as error:
            detail = error.stderr if isinstance(error, subprocess.CalledProcessError) else str(error)
            parser.exit(1, f"{label}: {detail}\n")
        for index, (call, host_result, lean_result) in enumerate(zip(calls, host, lean), 1):
            try:
                check_call(call, host_result, lean_result)
            except ValueError as error:
                parser.exit(1, f"{label}, step {index}, {call.wire()}: {error}\n")
        total += len(calls)
        print(f"{label}: matched {len(calls)} steps")
    print(f"Lean and the pinned host matched {total} storage sequence steps")


if __name__ == "__main__":
    main()
