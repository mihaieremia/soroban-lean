#!/usr/bin/env python3
"""Compare contract instance and code TTL transitions on the pinned host and Lean."""

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess

from test_int256 import VOID
from test_vm import ROOT, run_json


INITIAL_TTL = 4095
MAX_TTL = 6_311_999
MAX_U32 = (1 << 32) - 1
TTL_IMPORTS = {("l", field) for field in ("8", "9", "c", "d", "g")}
INVALID_LIMITS = {"status": "error", "kind": "Storage", "code": "InvalidInput"}
NOT_A_CONTRACT = {"status": "error", "kind": "Object", "code": "InvalidInput"}
HOST_PANIC = {"status": "error", "kind": "WasmVm", "code": "InvalidAction"}
LEAN_PANIC = {"status": "error", "kind": "unreachable", "detail": ""}


@dataclass(frozen=True)
class Step:
    label: str
    wire: str
    expected: dict
    lean_expected: dict | None = None


def ttl(label, instance, code):
    return Step(label, "@ttl", {"status": "ok", "instance": instance, "code": code})


def call(label, export, *args, expected=VOID, lean_expected=None):
    params = ",".join(f"u32:{arg}" if isinstance(arg, int) else arg for arg in args)
    return Step(label, f"{export}@{params}", expected, lean_expected)


def legacy_cases():
    return (
        ttl("fresh registration seeds both TTLs", INITIAL_TTL, INITIAL_TTL),
        call("threshold lower than current TTL does nothing", "current", 4094, 6000),
        ttl("both TTLs stay at the seed", 4095, 4095),
        call("threshold equal to current TTL extends both", "current", 4095, 5000),
        ttl("both reach the requested live-until", 5000, 5000),
        call("instance scope", "instance", 5000, 7000),
        ttl("instance update preserves code", 7000, 5000),
        call("code threshold is independent of instance", "code", 4999, 8000),
        ttl("code below the threshold condition stays unchanged", 7000, 5000),
        call("code scope", "code", 5000, 8000),
        ttl("code update preserves instance", 7000, 8000),
        call("combined call extends only the qualifying instance", "both", 7000, 9000),
        ttl("code over threshold remains unchanged", 9000, 8000),
        call("combined call extends only the qualifying code", "both", 8000, 8500),
        ttl("instance over threshold remains unchanged", 9000, 8500),
        call("combined target can equal existing TTL", "both", 9000, 9000),
        ttl("existing instance TTL stays intact", 9000, 9000),
        call("clamp persistent instance and code to network maximum", "both", MAX_U32, MAX_U32),
        ttl("clamped maximum", MAX_TTL, MAX_TTL),
    )


def bounded_cases():
    instance_before_cap = 5095
    remaining = MAX_TTL - instance_before_cap
    return (
        ttl("fresh registration seeds both TTLs", INITIAL_TTL, INITIAL_TTL),
        call("minimum exactly equals capped extension", "limits_instance", 9000, 600, 600),
        ttl("instance-only bump is bounded by maximum extension", 4695, 4095),
        call("code misses minimum by one ledger", "limits_code", 4400, 306, 500),
        ttl("failed minimum check is a successful no-op", 4695, 4095),
        call("code reaches minimum exactly", "limits_code", 4400, 305, 500),
        ttl("code-only bump preserves instance", 4695, 4400),
        call("both scopes calculate the minimum independently", "limits_both", 6000, 1500, 1900),
        ttl("only code reaches minimum", 4695, 6000),
        call("bounded combined call extends only instance", "limits_both", 6000, 1, 400),
        ttl("code already at target remains unchanged", instance_before_cap, 6000),
        call("lower target does not shorten instance lifetime", "limits_instance", 5000, 0, 100),
        ttl("lower target leaves both TTLs", instance_before_cap, 6000),
        call("code capped at network maximum", "limits_code", MAX_U32, 0, MAX_U32),
        ttl("code remains separately observable", instance_before_cap, MAX_TTL),
        call("network cap can leave the extension below minimum", "limits_instance",
             MAX_U32, remaining + 1, MAX_U32),
        ttl("minimum is checked after the network clamp", instance_before_cap, MAX_TTL),
        call("remaining network extension meets minimum exactly", "limits_instance",
             MAX_U32, remaining, MAX_U32),
        ttl("instance and code at maximum", MAX_TTL, MAX_TTL),
        call("zero cap permits a successful no-op", "limits_both", MAX_U32, 0, 0),
        ttl("zero cap does not modify either TTL", MAX_TTL, MAX_TTL),
    )


def rollback_cases():
    steps = [ttl("fresh registration seeds both TTLs", INITIAL_TTL, INITIAL_TTL)]
    for export in ("current", "both", "instance", "code"):
        steps.append(call(f"{export} rejects threshold above target", export, 6001, 6000,
                          expected=INVALID_LIMITS))
        steps.append(ttl(f"{export} failure leaves both TTLs", INITIAL_TTL, INITIAL_TTL))
    for export in ("limits_both", "limits_instance", "limits_code"):
        steps.append(call(f"{export} rejects inverted range", export, 6000, 100, 99,
                          expected=INVALID_LIMITS))
        steps.append(ttl(f"{export} failure leaves both TTLs", INITIAL_TTL, INITIAL_TTL))
    steps.extend((
        call("account cannot be a contract TTL target", "address_instance", "address:other",
             INITIAL_TTL, 6000, expected=NOT_A_CONTRACT),
        ttl("wrong address leaves both TTLs", INITIAL_TTL, INITIAL_TTL),
        call("rollback successful combined bump after Wasm trap", "extend_then_panic",
             INITIAL_TTL, 8000, expected=HOST_PANIC, lean_expected=LEAN_PANIC),
        ttl("trapped instance and code TTL writes roll back", INITIAL_TTL, INITIAL_TTL),
        call("rollback instance bump on later host rejection", "extend_then_reject",
             INITIAL_TTL, 8000, expected=INVALID_LIMITS),
        ttl("tentative instance TTL write rolls back", INITIAL_TTL, INITIAL_TTL),
        call("next invocation can update the code", "code", INITIAL_TTL, 7000),
        ttl("successful invocation after failures commits", INITIAL_TTL, 7000),
    ))
    return tuple(steps)


def check_fixture_imports(binary, wasm):
    inspected = run_json(binary, "--inspect", wasm.resolve())
    actual = {(entry["module"], entry["field"]) for entry in inspected["imports"]}
    missing = sorted(TTL_IMPORTS - actual)
    if missing:
        raise ValueError("fixture is missing host imports: " + ", ".join(map(":".join, missing)))


def check_sequence(binary, wasm, steps, *, lean=False):
    command = [str(binary.resolve()), "--contract-ttl", str(wasm.resolve()),
               *(step.wire for step in steps)]
    completed = subprocess.run(command, capture_output=True, check=True, text=True, timeout=30)
    actual = json.loads(completed.stdout)
    if not isinstance(actual, list) or len(actual) != len(steps):
        raise ValueError(f"{binary.name}: expected {len(steps)} results, got {actual!r}")
    for index, (result, step) in enumerate(zip(actual, steps), 1):
        expected = step.expected
        if result == expected or (lean and step.lean_expected is not None
                                  and result == step.lean_expected):
            continue
        raise ValueError(
            f"{binary.name}, step {index} ({step.label}): expected {expected!r}, got {result!r}"
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, required=True, help="compiled contract TTL fixture")
    parser.add_argument("--oracle", type=Path, required=True, help="soroban-host-oracle binary")
    parser.add_argument("--lean", type=Path, required=True, help="soroban-vm binary")
    args = parser.parse_args()

    inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
    pinned = {key: inventory[key] for key in ("protocol", "host_revision")}
    try:
        version = run_json(args.oracle, "--version")
        if version != pinned:
            raise ValueError(f"oracle provenance differs from the pinned host: {version!r}")
        check_fixture_imports(args.lean, args.wasm)
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        parser.exit(1, f"fixture setup failed: {error}\n")

    groups = (
        ("legacy extension", legacy_cases()),
        ("bounded extension", bounded_cases()),
        ("validation and rollback", rollback_cases()),
    )
    for label, steps in groups:
        try:
            check_sequence(args.oracle, args.wasm, steps)
            check_sequence(args.lean, args.wasm, steps, lean=True)
        except (OSError, subprocess.SubprocessError, ValueError) as error:
            detail = error.stderr if isinstance(error, subprocess.CalledProcessError) else str(error)
            parser.exit(1, f"{label}: {detail or error}\n")
    print(f"Lean and the pinned host matched {sum(len(steps) for _, steps in groups)} contract TTL steps")


if __name__ == "__main__":
    main()
