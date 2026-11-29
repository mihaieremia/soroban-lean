#!/usr/bin/env python3
"""Strictly replay one linked Wasmi Call proof for the pinned nullary U32 ledger imports."""

import argparse
import json
import os
from pathlib import Path
import subprocess

import test_native_dispatch_ledger_getters as getters


ROOT = getters.ROOT
NAME = "NativeLedgerU32Call"
SOURCE = ROOT / "examples/native-ledger-u32-call/Bridge.lean"
THEOREMS = [f"{NAME}.{name}" for name in (
    "pinned_import", "modeled_call", "dispatch_receipt", "linked_call",
)]
IMPORTS = {
    "x/2": "get_ledger_version",
    "x/3": "get_ledger_sequence",
    "x/8": "get_max_live_until_ledger",
}
WASMI = ROOT / "examples/native-wasmi-host-call/Call.lean"
X2_CALL = ROOT / "examples/native-dispatch-x2/WasmiCall.lean"


def verify_inputs(args, inventory):
    revision = inventory["host_revision"]
    getters_file = args.getters / "native-dispatch-ledger-getters.json"
    getters_data = getters.read(getters_file)
    call_file = args.call / "native-dispatch-x2-wasmi-call.json"
    call = getters.read(call_file)
    for report in (getters_data, call):
        if (report["host_revision"], report["protocol"]) != (revision, inventory["protocol"]):
            raise ValueError("the dispatcher inputs use different protocol or host pins")
    expected_getter_theorems = {f"{getters.NAMESPACE}.{name}" for names in getters.PROOFS.values() for name in names}
    if (set(getters_data["checked_theorems"]) != expected_getter_theorems or
            "NativeDispatchX2.WasmiCall.dispatch_receipt" not in call["checked_theorems"]):
        raise ValueError("missing checked shared Host and typed Wasmi call theorems")
    if getters_data["imports"] != {name: binding for name, binding in IMPORTS.items() if name != "x/2"}:
        raise ValueError("the native getter import names changed")

    args.shared_host = args.call / "shared-host"
    _, _, _, original_inputs = getters.check_inputs(args, revision)
    if original_inputs != getters_data["input_reports_sha256"]:
        raise ValueError("the getter evidence uses a different shared Host or x/2 package")
    for name, expected in call["input_reports_sha256"].items():
        getters.verify_hash(args.call / name, expected)
    native_file = args.call / "wasmi-call/native-wasmi-host-call.json"
    native = getters.read(native_file)
    if native["host_revision"] != revision or not {
        "NativeWasmiHostCall.linked_call", "NativeWasmiHostCall.vm_call",
    } <= set(native["checked_theorems"]):
        raise ValueError("missing pinned Wasmi call correctness theorems")
    getters.verify_hash(WASMI, native["model_sha256"])
    getters.verify_hash(ROOT / "SorobanLean/Wasm/VM.lean", native["vm_model_sha256"])
    getters.verify_hash(X2_CALL, call["proof_source_sha256"])
    for name, expected in getters_data["proof_sources_sha256"].items():
        getters.verify_hash(getters.EXAMPLE / f"{name}.lean", expected)

    original = args.getters / "source"
    source_pins = getters_data["host_sources_sha256"]
    for file in ("soroban-env-common/env.json", getters.DISPATCH_SOURCE, getters.HOST):
        expected = (getters.HOST_SOURCES | getters.LEDGER_SOURCES)[file]
        if source_pins[file] != expected:
            raise ValueError(f"the getter evidence changed the source pin for {file}")
        getters.verify_hash(original / file, expected)
    rows = {
        f'{module["export"]}/{row["export"]}': row
        for module in getters.read(original / "soroban-env-common/env.json")["modules"]
        for row in module["functions"]
    }
    for name, binding in IMPORTS.items():
        row = rows[name]
        if (row["name"], row["args"], row["return"], set(row)) != (
            binding, [], "U32Val", {"export", "name", "args", "return", "docs"},
        ):
            raise ValueError(f"{name} is no longer an unguarded nullary U32Val dispatcher")
    return {path.name: getters.digest(path) for path in (getters_file, call_file, native_file)}


def replay(args):
    proof = args.output / "proof"
    extras = [args.x2 / directory / ".lake/build/lib/lean" for directory in (
        "wire/proof", "wire/value-abi/proof", "errors/proof", "fuel/proof", "fuel/wasmi/proof",
        "charge/refcell/native-budget/proof", "dispatcher/proof", "fuel-error/proof", "linker/proof",
    )]
    paths = (proof, args.getters / "proof", args.call / "proof", *extras)
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, paths))}
    sources = {
        "NativeWasmiHostCall/Call": WASMI,
        NAME: SOURCE,
    }
    for module, source in sources.items():
        path = proof / f"{module}.lean"
        path.parent.mkdir(parents=True, exist_ok=True)
        content = source.read_text()
        if source == WASMI:
            # The current core reserves the standalone token host. Quoting the
            # local identifier keeps the original Name and theorem unchanged.
            for token in ("(host : VM.Host", ": host imported", "m host limits"):
                content = content.replace(token, token.replace("host", "«host»"))
        path.write_text(content)
        subprocess.run(
            ["lake", "env", "lean", f"--root={proof}", "-o", path.with_suffix(".olean"), path],
            cwd=args.x2 / "ledger/ledger/proof", env=env, check=True,
        )
    return {name: getters.digest(proof / f"{name}.lean") for name in sources}


def check(args):
    for option in ("getters", "call", "x2", "output"):
        setattr(args, option, getattr(args, option).resolve())
    output = args.output
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty evidence directory: {output}")
    audits = [line.removeprefix("#audit_soroban_theorem ") for line in SOURCE.read_text().splitlines()
              if line.startswith("#audit_soroban_theorem ")]
    if audits != THEOREMS:
        raise ValueError("the ledger U32 call audit list changed")
    inventory = getters.read(ROOT / "coverage/protocol-30.json")
    reports = verify_inputs(args, inventory)
    sources = replay(args)
    report = output / "native-ledger-u32-call.json"
    report.write_text(json.dumps({
        "scope": "linked-Wasmi-call-to-pinned-nullary-U32-ledger-dispatchers",
        "protocol": inventory["protocol"],
        "host_revision": inventory["host_revision"],
        "imports": IMPORTS,
        "component_reports_sha256": reports,
        "proof_sources_sha256": sources,
        "checked_theorems": audits,
        "boundaries": [
            "Starts at a bounded, admitted Wasmi Call with matched store, function, trampoline and successor lookup.",
            "The call and value stacks have capacity, and the live Host has clone room, enabled metering and an idle budget.",
            "The result observes the saved successor or trap, raw i64 payload, updated fuel counters and shared Host meter.",
        ],
    }, indent=2) + "\n")
    print(report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("getters", "call", "x2", "output"):
        parser.add_argument(f"--{option}", type=Path, required=True)
    try:
        check(parser.parse_args())
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native ledger U32 call audit failed: {error}\n")
