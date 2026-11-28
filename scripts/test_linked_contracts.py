#!/usr/bin/env python3
"""Compare linked Wasm calls on the pinned Stellar host and Lean."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess

from test_vm import ROOT, run_json


def contract_id(salt_byte):
    # HashIDPreimage::ContractId with zero network ID, an Ed25519 account,
    # a repeated 0x01 public key, and the supplied repeated salt byte.
    preimage = struct.pack(">I32sIII", 8, bytes(32), 0, 0, 0)
    return sha256(preimage + bytes([1]) * 32 + bytes([salt_byte]) * 32).hexdigest()


CALLER = contract_id(0)
CALLEE = contract_id(1)


def val(kind, value):
    return {"type": kind, "value": value}


def byte_value(value):
    return val("bytes", value)


def success(value):
    return {"status": "ok", **value}


def failure(kind, code):
    return {"status": "error", "kind": kind, "code": code}


def event(contract, step, data):
    return {
        "type": "contract",
        "contract_id": contract,
        "topics": [val("u32", str(step))],
        "data": data,
    }


def cases():
    read_caller = "read@void:"
    read_callee = "relay@callee,symbol:read,void:"

    def result(step, value, *events):
        return step, {"result": value, "events": list(events)}

    def receive(step, arg, answer, callee_effect=None):
        events = [event(CALLER, 1, arg)]
        if callee_effect is not None:
            events.append(event(CALLEE, 2, callee_effect))
        events.append(event(CALLER, 3, answer))
        return result(step, success(answer), *events)

    original = byte_value("0080")
    appended = byte_value("0080ff")
    yield receive("run@callee,symbol:append,bytes:0080", original, appended, appended)
    yield result(read_caller, success(original))
    yield result(read_callee, success(appended))

    yield result("relay@callee,symbol:auth,self", success(val("void", "")))
    yield result("relay@callee,symbol:authargs,self", success(val("void", "")))
    yield result("relay@callee,symbol:auth,callee", failure("Auth", "InvalidAction"))
    yield result("relay@callee,symbol:missing,void:", failure("WasmVm", "MissingValue"))
    yield result("relay@callee,symbol:__reserved,void:", failure("Context", "InvalidAction"))
    yield result("read@", failure("WasmVm", "UnexpectedSize"))

    original = byte_value("01")
    appended = byte_value("01ff")
    yield receive("catch@callee,symbol:append,bytes:01", original, val("vec", [appended]), appended)

    kept = byte_value("02")
    caught_contract_error = val("vec", [val("error", "0/42")])
    yield receive("catch@callee,symbol:fail,bytes:02", kept, caught_contract_error)
    yield result(read_caller, success(kept))
    yield result(read_callee, success(appended))

    yield result("run@callee,symbol:fail,bytes:03", failure("Contract", 42))
    yield result(read_caller, success(kept))
    yield result(read_callee, success(appended))

    # The callee succeeds before the caller fails. Rollback covers both stores.
    yield result("abort@callee,symbol:append,bytes:03", failure("Contract", 43))
    yield result(read_caller, success(kept))
    yield result(read_callee, success(appended))

    kept = byte_value("04")
    caught_host_error = val("vec", [val("error", "2/6")])
    yield receive("catch@callee,symbol:trap,bytes:04", kept, caught_host_error)
    yield result("run@callee,symbol:trap,bytes:05", failure("WasmVm", "InvalidAction"))
    yield result(read_caller, success(kept))
    yield result(read_callee, success(appended))

    # The callee attempts to call the caller while it is already active.
    caller_address = val("contract-address", CALLER)
    yield receive("catch@callee,symbol:bounce,self", caller_address, caught_host_error)
    yield result("relay@callee,symbol:bounce,self", failure("Context", "InvalidAction"))

    # Direct self-calls use the same reentry policy.
    yield result("relay@self,symbol:read,void:", failure("Context", "InvalidAction"))
    yield result(read_caller, success(caller_address))
    yield result(read_callee, success(appended))


def check_sequence(runner, caller, callee, vectors, options=()):
    command = [
        str(runner.resolve()), "--linked", str(caller.resolve()), str(callee.resolve()),
        *map(str, options),
        *(step for step, _ in vectors),
    ]
    completed = subprocess.run(command, capture_output=True, check=True, text=True, timeout=30)
    actual = json.loads(completed.stdout)
    if not isinstance(actual, list) or len(actual) != len(vectors):
        raise ValueError(f"{runner}: expected {len(vectors)} results, got {actual!r}")
    for (step, expected), observed in zip(vectors, actual):
        if observed != expected:
            raise ValueError(f"{runner} {step}: expected {expected!r}, got {observed!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--caller", type=Path, required=True, help="compiled caller.wat")
    parser.add_argument("--callee", type=Path, required=True, help="compiled callee.wat")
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
        for runner in (args.oracle, args.lean):
            check_sequence(runner, args.caller, args.callee, vectors)
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        detail = error.stderr if isinstance(error, subprocess.CalledProcessError) else str(error)
        parser.exit(1, f"{detail or error}\n")
    print(f"Lean and the pinned host matched {len(vectors)} linked Wasm invocation results")


if __name__ == "__main__":
    main()
