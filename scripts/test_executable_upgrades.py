#!/usr/bin/env python3
"""Exercise executable changes and system events in the two-contract runner."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from test_linked_contracts import CALLER, check_sequence, failure, success, val
from test_vm import ROOT, run_json


def executable(code):
    return val("vec", [val("symbol", "Wasm"), val("bytes", code)])


def upgrade_event(old, new):
    return {
        "type": "system",
        "contract_id": CALLER,
        "topics": [val("symbol", "executable_update"), old, new],
        "data": val("vec", []),
    }


def result(step, value, *events):
    return step, {"result": value, "events": list(events)}


def cases(current, replacement):
    void = success(val("void", ""))
    first = success(val("u32", "1"))
    second = success(val("u32", "2"))
    stored = success(val("u32", "37"))
    old, new = map(executable, (current, replacement))
    tag = "616263"
    reference = val("vec", [
        val("symbol", "ExternalRef"),
        val("map", [
            [val("symbol", "owner"), val("contract-address", CALLER)],
            [val("symbol", "tag"), val("string", tag)],
        ]),
    ])
    yield [
        result("put@u32:1,u32:37", void),
        result("upgrade@bytes:00", failure("Object", "UnexpectedSize")),
        result("upgrade@bytes:" + "00" * 32, failure("Storage", "MissingValue")),
        result(f"abort@bytes:{replacement}", failure("Contract", 43)),
        result("get@u32:1", stored),
        result("version@", first),
        result(f"upgrade@bytes:{replacement}", void, upgrade_event(old, new)),
        result("get@u32:1", stored),
        result("version@", second),
        result(f"upgrade@bytes:{current}", void, upgrade_event(new, old)),
        result("version@", first),
    ]
    yield [
        result("put@u32:1,u32:37", void),
        result(f"reference@self,executable-tag:{tag}", failure("Storage", "MissingValue")),
        result(f"put@executable-tag:{tag},bytes:{replacement}", void),
        result(f"reference@self,executable-tag:{tag}", void, upgrade_event(old, reference)),
        result("version@", second),
        result("get@u32:1", stored),
        result(f"put@executable-tag:{tag},bytes:{current}", void),
        result("version@", first),
        result("get@u32:1", stored),
    ]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--current", type=Path, required=True)
    parser.add_argument("--replacement", type=Path, required=True)
    parser.add_argument("--oracle", type=Path, required=True)
    parser.add_argument("--lean", type=Path, required=True)
    args = parser.parse_args()

    inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
    pinned = {key: inventory[key] for key in ("protocol", "host_revision")}
    try:
        version = run_json(args.oracle, "--version")
        if version != pinned:
            raise ValueError(f"oracle provenance differs from the pinned host: {version!r}")
        current = sha256(args.current.read_bytes()).hexdigest()
        replacement = sha256(args.replacement.read_bytes()).hexdigest()
        sequences = list(cases(current, replacement))
        for vectors in sequences:
            for runner in (args.oracle, args.lean):
                check_sequence(runner, args.current, args.replacement, vectors)
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        detail = error.stderr if isinstance(error, subprocess.CalledProcessError) else str(error)
        parser.exit(1, f"{detail or error}\n")
    print(f"Lean and the pinned host matched {sum(map(len, sequences))} executable-upgrade steps")


if __name__ == "__main__":
    main()
