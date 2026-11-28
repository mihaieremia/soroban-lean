#!/usr/bin/env python3
"""Compare upload, deployment, constructor effects, and rollback with the pinned host."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess

from test_linked_contracts import CALLER, contract_id, event, failure, success, val
from test_linked_sac import asset_signature
from test_vm import ROOT, run_json


MISSING = failure("Storage", "MissingValue")
EXISTING = failure("Storage", "ExistingValue")
CONTEXT = failure("Context", "InvalidAction")
UNAUTHORIZED = failure("Auth", "InvalidAction")
INVALID_WASM = failure("WasmVm", "InvalidAction")
VOID = success(val("void", ""))
SOURCE = "address:" + "01" * 32


def result(step, value, *events):
    return step, {"result": value, "events": list(events)}


def invoke(target, export, args, value, *events):
    return result(f"invoke@{target},{export}{''.join(',' + arg for arg in args)}", value, *events)


def upload(wasm, digest):
    return result(f"upload@{wasm.hex()}", success(val("bytes", digest)))


def salt(byte):
    return bytes([byte] * 32).hex()


def create(operation, byte, digest, auth, args, value, *events):
    return result(f"{operation}@{salt(byte)},{digest},{auth}{''.join(',' + arg for arg in args)}",
                  value, *events)


def caller_child_id(byte):
    # ENVELOPE_TYPE_CONTRACT_ID, network ID, preimage from address, SC_ADDRESS_TYPE_CONTRACT.
    prefix = struct.pack(">I32sII", 8, bytes(32), 0, 1)
    return sha256(prefix + bytes.fromhex(CALLER) + bytes([byte] * 32)).hexdigest()


def addr(identifier):
    return f"contract-address:{identifier}"


def contract(identifier):
    return success(val("contract-address", identifier))


def number(number_):
    return success(val("u32", str(number_)))


def cases(plain, initialized, nonvoid, legacy):
    plain_hash = sha256(plain).hexdigest()
    init_hash = sha256(initialized).hexdigest()
    nonvoid_hash = sha256(nonvoid).hexdigest()
    legacy_hash = sha256(legacy).hexdigest()
    missing_hash = "00" * 32
    failure_43 = failure("Contract", 43)

    init = contract_id(2)
    init_arg = val("u32", "28")
    yield [
        result("upload@00", INVALID_WASM),
        create("create", 1, missing_hash, "auth", [], MISSING),
        upload(plain, plain_hash),
        upload(plain, plain_hash),
        create("create", 1, plain_hash, "noauth", [], UNAUTHORIZED),
        create("create", 1, plain_hash, "auth", [], contract(contract_id(1))),
        create("create", 1, plain_hash, "auth", [], EXISTING),
        invoke(addr(contract_id(1)), "read", [], number(7)),
        upload(initialized, init_hash),
        create("create-v2", 2, init_hash, "noauth", ["u32:28"], UNAUTHORIZED),
        create("create-v2", 2, init_hash, "auth", ["u32:99"], CONTEXT),
        invoke(addr(init), "read", [], MISSING),
        create("create-v2", 2, init_hash, "auth", ["u32:28"], contract(init),
               event(init, 9, init_arg)),
        invoke(addr(init), "read", [], success(init_arg)),
        invoke(addr(init), "__constructor", ["u32:44"], CONTEXT),
        invoke(addr(init), "read", [], success(init_arg)),
        create("create-v2", 3, plain_hash, "auth", ["u32:0"], CONTEXT),
        create("create-v2", 3, plain_hash, "auth", [], contract(contract_id(3))),
        invoke(addr(contract_id(3)), "read", [], number(7)),
        upload(nonvoid, nonvoid_hash),
        create("create-v2", 4, nonvoid_hash, "auth", [], failure("Value", "UnexpectedType")),
        invoke(addr(contract_id(4)), "read", [], MISSING),
        upload(legacy, legacy_hash),
        create("create-v2", 5, legacy_hash, "auth", ["u32:0"], CONTEXT),
        create("create-v2", 5, legacy_hash, "auth", [], contract(contract_id(5))),
        invoke(addr(contract_id(5)), "read", [], number(6)),
        invoke(SOURCE, "read", [], failure("Value", "UnexpectedType")),
    ]

    child = caller_child_id(1)
    abort_child = caller_child_id(2)
    referenced = caller_child_id(3)
    tag = "executable-tag:6c696665"
    init_arg = val("u32", "42")
    executable = val("vec", [val("symbol", "Wasm"), val("bytes", init_hash)])
    # The caller's own failed invocations have performed the child operation already.
    yield [
        invoke("self", "upload", ["bytes:00"], INVALID_WASM),
        invoke("self", "abort_upload", [f"bytes:{initialized.hex()}"], failure_43),
        invoke("self", "new", ["self", f"bytes:{init_hash}", f"bytes:{salt(1)}"], MISSING),
        invoke("self", "upload", [f"bytes:{initialized.hex()}"], success(val("bytes", init_hash))),
        invoke("self", "new_v2", [SOURCE, f"bytes:{init_hash}", f"bytes:{salt(1)}", "u32:42"],
               UNAUTHORIZED),
        invoke("self", "new_v2", ["self", f"bytes:{init_hash}", f"bytes:{salt(1)}", "u32:42"],
               contract(child), event(child, 9, init_arg)),
        invoke(addr(child), "read", [], success(init_arg)),
        invoke("self", "executable", [addr(child)], success(executable)),
        invoke("self", "abort_create", ["self", f"bytes:{init_hash}", f"bytes:{salt(2)}", "u32:42"],
               failure_43),
        invoke(addr(abort_child), "read", [], MISSING),
        invoke("self", "new_v2", ["self", f"bytes:{init_hash}", f"bytes:{salt(2)}", "u32:42"],
               contract(abort_child), event(abort_child, 9, init_arg)),
        invoke(addr(abort_child), "read", [], success(init_arg)),
        invoke("self", "new_ref", ["self", "self", tag, f"bytes:{salt(3)}", "u32:42"], MISSING),
        invoke("self", "put_tag", [tag, f"bytes:{init_hash}"], VOID),
        invoke("self", "new_ref", ["self", "self", tag, f"bytes:{salt(3)}", "u32:42"],
               contract(referenced), event(referenced, 9, init_arg)),
        invoke(addr(referenced), "read", [], success(init_arg)),
        invoke("self", "executable", [addr(referenced)], success(executable)),
    ]

    native, name, _ = asset_signature("native")
    yield [
        invoke("self", "new_sac", ["bytes:00000000"], contract(native)),
        invoke(addr(native), "decimals", [], number(7)),
        invoke(addr(native), "name", [], success(val("string", name))),
        invoke("self", "new_sac", ["bytes:00000000"], EXISTING),
    ]


def check_sequence(runner, driver, vectors):
    command = [str(runner.resolve()), "--lifecycle", str(driver.resolve()),
               *(step for step, _ in vectors)]
    completed = subprocess.run(command, capture_output=True, check=True, text=True, timeout=30)
    actual = json.loads(completed.stdout)
    if not isinstance(actual, list) or len(actual) != len(vectors):
        raise ValueError(f"{runner}: expected {len(vectors)} results, got {actual!r}")
    for (step, expected), observed in zip(vectors, actual, strict=True):
        if observed != expected:
            preview = step if len(step) < 180 else step[:177] + "..."
            raise ValueError(f"{runner} {preview}: expected {expected!r}, got {observed!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for fixture in ("driver", "plain", "initialized", "nonvoid", "legacy"):
        parser.add_argument(f"--{fixture}", type=Path, required=True, help=f"compiled {fixture}.wat")
    parser.add_argument("--oracle", type=Path, required=True, help="soroban-host-oracle binary")
    parser.add_argument("--lean", type=Path, help="soroban-vm binary")
    args = parser.parse_args()

    inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
    pinned = {key: inventory[key] for key in ("protocol", "host_revision")}
    try:
        version = run_json(args.oracle, "--version")
        if version != pinned:
            raise ValueError(f"oracle provenance differs from the pinned host: {version!r}")
        sequences = list(cases(*(path.read_bytes() for path in
                                 (args.plain, args.initialized, args.nonvoid, args.legacy))))
        for runner in (args.oracle, args.lean):
            if runner is not None:
                for vectors in sequences:
                    check_sequence(runner, args.driver, vectors)
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        detail = (error.stderr or error.stdout) if isinstance(error, subprocess.CalledProcessError) else str(error)
        parser.exit(1, f"{detail or error}\n")
    prefix = "Lean and the pinned host" if args.lean is not None else "The pinned host"
    print(f"{prefix} matched {sum(map(len, sequences))} lifecycle fixture steps")


if __name__ == "__main__":
    main()
