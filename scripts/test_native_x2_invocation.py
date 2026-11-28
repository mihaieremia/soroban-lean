#!/usr/bin/env python3
"""Compose the pinned x/2 fixture from raw VM entry through final Host writeback."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

from test_native_dispatch_x2_shared_host import check_rc, check_x2, verify_hash
from test_native_x2_vm_execution import EXAMPLE as VM_PROBE, SOURCES as VM_SOURCES, VM, check_observations
from test_native_x2_export_preflight import (
    EXAMPLE as PREFLIGHT_EXAMPLE, FIXTURE_THEOREM as PREFLIGHT_FIXTURE, THEOREM as PREFLIGHT_CONTROL,
)
from test_native_x2_final_settlement import (
    EXPORT_EXAMPLE, EXPORT_MODULES, PROOF_DEPENDENCIES, ROOT, digest, require_report, verify_inputs,
)


EXAMPLES = ROOT / "examples"
FIXTURE = EXAMPLES / "native-dispatch-x2"
INVOCATION_MODULES = (
    "Invocation", "FixtureInvocation", "FixtureInvocationModel", "InvocationEntry", "FixtureInvocationEntry",
    "InvocationArguments", "FixtureRawInvocation",
)
EXACT_THEOREMS = (
    "NativeDispatchX2.FixtureInvocationModel.exact_fixture_model",
    "NativeDispatchX2.FixtureInvocationEntry.exact_fixture_from_entry",
    "NativeDispatchX2.FixtureRawInvocation.exact_fixture_raw_invocation",
)
COMPOSED_PREFLIGHT = "NativeDispatchX2.FixturePreflight.exact_fixture_with_preflight"
COMPOSED_GUARDS = "NativeDispatchX2.FixtureGuarded.exact_fixture_with_guards"
COMPOSED_ADMISSION = "NativeDispatchX2.FixtureDynamicAdmission.exact_fixture_admitted_and_guarded"
ADMISSION_MODULES = ("Code/Types", "Code/Funs", "ArtifactBytes", "Bridge")
DYNAMIC_EXAMPLE = EXAMPLES / "native-wasmi-dynamic-admission"
DYNAMIC_THEOREMS = {
    "NativeWasmiDynamicAdmission.admission_preserves_or_replaces_buffer",
    "NativeWasmiDynamicAdmission.exact_fixture_initializes_i64",
}
ARGUMENT_SOURCES = {
    "soroban-env-host/src/host/declared_size.rs": "d7dba05a3added5b195a2d3985fe7a6261055e30967cb71ccbedcafe54f91e5e",
    "soroban-env-host/src/host/metered_clone.rs": VM_SOURCES["soroban-env-host/src/host/metered_clone.rs"],
}


def check_address(path, prefix_report, wasm, inventory):
    path = path.resolve()
    report = path / "native-dispatch-x2-wasmi-address.json"
    address = require_report(report, inventory, {
        "NativeDispatchX2.WasmiAddress.fixture_ready", "NativeDispatchX2.WasmiAddress.exact_fixture_shape",
    })
    verify_hash(prefix_report, address["prefix_report_sha256"])
    verify_hash(wasm, address["artifact_sha256"])
    verify_hash(FIXTURE / "WasmiAddress.lean", address["proof_source_sha256"])
    machine_report = path / "wasmi-call/native-wasmi-host-call.json"
    verify_hash(machine_report, address["machine_report_sha256"])
    machine = require_report(machine_report, inventory, {"NativeWasmiHostCall.linked_call"})
    source = EXAMPLES / "native-wasmi-host-call/Call.lean"
    verify_hash(source, machine["model_sha256"])
    return source, {report.name: digest(report), machine_report.name: digest(machine_report)}


def check_runtime(path, prefix, inventory):
    report = path / "native-x2-vm-execution.json"
    data = json.loads(report.read_text())
    if (data["host_revision"], data["protocol"]) != (inventory["host_revision"], inventory["protocol"]):
        raise ValueError("the native Soroban probe differs from the pinned host")
    if data["host_sources_sha256"] != VM_SOURCES:
        raise ValueError("the native Soroban probe differs from the pinned source files")
    prefix_report = prefix / "native-dispatch-x2.json"
    verify_hash(prefix_report, data["compiled_prefix_report_sha256"])
    verify_hash(prefix / "contract.wasm", data["artifact"]["sha256"])
    verify_hash(path / "contract.wasm", data["artifact"]["sha256"])
    probe = data["native_probe"]
    for source in ("budget.rs", "probe.rs"):
        verify_hash(VM_PROBE / source, probe["probe_sources_sha256"][source])
    observations = path / "native-observations.txt"
    verify_hash(observations, probe["observations_sha256"])
    if check_observations(observations) != probe["observations"]:
        raise ValueError("the native Soroban probe report differs from its recorded output")
    return {report.name: digest(report)}


def check_vm_source(export):
    vm = (export / "source" / VM).read_bytes()
    harness = b"".join(b"\n\n" + (EXPORT_EXAMPLE / name).read_bytes()
                       for name in ("projection.rs", "probe.rs"))
    if not vm.endswith(harness) or hashlib.sha256(vm[:-len(harness)]).hexdigest() != VM_SOURCES[VM]:
        raise ValueError("the VM invocation source differs from the pinned host")
    for path, expected in ARGUMENT_SOURCES.items():
        verify_hash(export / "source" / path, expected)


def check_admission(path, prefix_report, wasm, inventory, *, filename, package, example, required):
    report = path / filename
    evidence = json.loads(report.read_bytes())
    if (evidence["host_revision"], evidence["protocol"]) != (inventory["host_revision"], inventory["protocol"]):
        raise ValueError(f"admission evidence uses a different protocol pin: {report}")
    verify_hash(prefix_report, evidence["prefix_report_sha256"])
    audit = evidence["lean_audit"]
    verify_hash(wasm, audit["artifact"]["sha256"])
    verify_hash(path / "contract.wasm", audit["artifact"]["sha256"])
    if not required <= set(audit["checked_theorems"]):
        raise ValueError(f"missing control or exact fixture audit: {report}")
    modules = {}
    for name in ADMISSION_MODULES:
        relative = f"{package}/{name}.lean"
        source = example / "Bridge.lean" if name == "Bridge" else path / "proof" / relative
        verify_hash(source, audit["lean_sources_sha256"][relative])
        modules[relative] = source
    return modules, {report.name: digest(report)}


def check_store_borrow(path, inventory):
    report = path / "native-vm-store-borrow.json"
    evidence = require_report(report, inventory, {
        "NativeDispatchX2.StoreBorrow.access_releases",
        "NativeDispatchX2.StoreBorrow.access_contended",
        "NativeDispatchX2.StoreBorrow.call_settlement_releases",
    })
    if evidence["host_sources_sha256"][VM] != VM_SOURCES[VM]:
        raise ValueError("the Store borrow evidence uses a different VM source")
    modules = {}
    for name, source in (
        ("StoreBorrowSource", path / "proof/NativeDispatchX2/StoreBorrowSource.lean"),
        ("StoreBorrow", FIXTURE / "StoreBorrow.lean"),
    ):
        relative = f"NativeDispatchX2/{name}.lean"
        verify_hash(source, evidence["proof_sources_sha256"][relative])
        modules[relative] = source
    modules["NativeDispatchX2/InvocationPhases.lean"] = FIXTURE / "InvocationPhases.lean"
    return modules, {report.name: digest(report)}


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty output directory: {output}")
    composed_guards = args.preflight is not None and args.store_borrow is not None
    if args.dynamic_admission is not None and not composed_guards:
        raise ValueError("dynamic admission composition requires --preflight and --store-borrow")
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_text())
    revision = inventory["host_revision"]
    prefix, export, reports = verify_inputs(
        argparse.Namespace(dispatch_evidence=args.prefix, export_evidence=args.export), inventory,
    )
    check_vm_source(export)
    if args.runtime is not None:
        reports.update(check_runtime(args.runtime.resolve(), prefix, inventory))
    sources_arg = argparse.Namespace(x2=prefix, rc=args.rc.resolve())
    rc_report, rc_sources = check_rc(sources_arg, revision)
    proof = output / "proof"
    prefix_report, wasm, artifact = check_x2(sources_arg, revision, proof)
    machine, address_reports = check_address(args.address, prefix_report, wasm, inventory)
    reports.update(address_reports)
    reports[rc_report.name] = digest(rc_report)

    modules = {
        **rc_sources,
        "NativeWasmiHostCall/Call.lean": machine,
        "NativeDispatchX2/SharedHost.lean": FIXTURE / "SharedHost.lean",
        "NativeDispatchX2/WasmiCall.lean": FIXTURE / "WasmiCall.lean",
        "NativeDispatchX2/WasmiAddress.lean": FIXTURE / "WasmiAddress.lean",
        **{f"NativeWasmiExport/Code/{name}.lean": export / "proof/NativeWasmiExport/Code" / f"{name}.lean"
           for name in EXPORT_MODULES},
        "NativeWasmiExport.lean": EXPORT_EXAMPLE / "Bridge.lean",
        **{f"NativeDispatchX2/{name}.lean": FIXTURE / f"{name}.lean"
           for name in ("FinalSettlement", "FinalSettlementModel", "SharedHostReady", *INVOCATION_MODULES)},
    }
    invocation_modules = INVOCATION_MODULES
    exact_theorems = EXACT_THEOREMS
    if args.preflight is not None:
        preflight, preflight_reports = check_admission(
            args.preflight.resolve(), prefix_report, wasm, inventory, filename="native-x2-export-preflight.json",
            package="NativeX2Preflight", example=PREFLIGHT_EXAMPLE, required={PREFLIGHT_CONTROL, PREFLIGHT_FIXTURE},
        )
        modules.update(preflight)
        modules["NativeDispatchX2/FixturePreflight.lean"] = FIXTURE / "FixturePreflight.lean"
        reports.update(preflight_reports)
        invocation_modules += ("FixturePreflight",)
        exact_theorems += (COMPOSED_PREFLIGHT,)
    if args.store_borrow is not None:
        borrow, borrow_reports = check_store_borrow(args.store_borrow.resolve(), inventory)
        modules.update(borrow)
        reports.update(borrow_reports)
        invocation_modules += ("StoreBorrow", "InvocationPhases")
    if composed_guards:
        modules["NativeDispatchX2/FixtureGuarded.lean"] = FIXTURE / "FixtureGuarded.lean"
        invocation_modules += ("FixtureGuarded",)
        exact_theorems += (COMPOSED_GUARDS,)
    if args.dynamic_admission is not None:
        dynamic, dynamic_reports = check_admission(
            args.dynamic_admission.resolve(), prefix_report, wasm, inventory,
            filename="native-wasmi-dynamic-admission.json", package="NativeWasmiDynamicAdmission",
            example=DYNAMIC_EXAMPLE, required=DYNAMIC_THEOREMS,
        )
        modules.update(dynamic)
        modules["NativeDispatchX2/FixtureDynamicAdmission.lean"] = FIXTURE / "FixtureDynamicAdmission.lean"
        reports.update(dynamic_reports)
        invocation_modules += ("FixtureDynamicAdmission",)
        exact_theorems += (COMPOSED_ADMISSION,)
    dependencies = [prefix / folder / ".lake/build/lib/lean" for folder in (*PROOF_DEPENDENCIES, "linker/proof")]
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, (proof, *dependencies)))}
    checked = []
    for relative, source in modules.items():
        target = proof / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, target)
        subprocess.run(
            ["lake", "env", "lean", f"--root={proof}", "-o", target.with_suffix(".olean"), target],
            cwd=prefix / "ledger/ledger/proof", env=env, check=True,
        )
        if target.stem in invocation_modules:
            checked.extend(line.split()[1] for line in target.read_text().splitlines()
                           if line.startswith("#audit_soroban_"))
    if not set(exact_theorems) <= set(checked):
        raise ValueError("missing audit for an exact fixture invocation theorem")

    shutil.copyfile(wasm, output / "contract.wasm")
    report = {
        "scope": "exact-x/2-fixture-projected-raw-invocation-through-Host-writeback",
        "protocol": inventory["protocol"],
        "host_revision": revision,
        "component_reports_sha256": reports,
        "invocation_host_sources_sha256": {VM: VM_SOURCES[VM], **ARGUMENT_SOURCES},
        "checked_proof_sources_sha256": {relative: digest(proof / relative) for relative in modules},
        "checked_theorems": checked,
        "artifact": {**artifact, "file": f"proof/{artifact['file']}", "wasm_file": "contract.wasm",
                     "theorem": exact_theorems[-1], "theorems": list(exact_theorems)},
        "boundaries": [
            "The initial store is metering-enabled with cleared fuel counters.",
            "The fixture has no arguments. The argument-vector charges precede InvokeVmFunction and guest input conversion has no elements to visit.",
            ("Extracted preflight resolves the exact nullary export under successful symbol conversion and a shared store borrow."
             if args.preflight is not None else "The encoded export preflight decision is an input."),
            ("The projected Store starts idle. The three mutable borrows release on returned successes and errors. Rust unwind remains outside scope."
             if composed_guards else "The initial mutable store borrow is an input."),
            "The no-op-on-missing path is outside scope.",
            "The supplied arena and CodeMap prefixes project valid initialized Wasmi allocations; raw Rust pointer and Arc behavior remain interpretation boundaries.",
            "The typed nullary root frame has stack capacity and uses the observed zero-drop, one-keep Return.",
            "The shared Host has a live allocation and clone room. The initial budget cell is idle.",
            "The dispatcher projection uses canonical U32 integrity and diagnostics-disabled error handling.",
            ("The dynamic call checks the decoded export and initializes a single i64 slot. Live deduplicated signature lookup remains projected."
             if args.dynamic_admission is not None else "Wasmi engine pre-entry checks are represented by the admitted execution path."),
            "Outer Stellar transaction admission and commit remain outside this artifact theorem.",
        ],
    }
    destination = output / "native-x2-invocation.json"
    destination.write_text(json.dumps(report, indent=2) + "\n")
    print(destination)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    inputs = {
        "prefix": "checked x/2 dispatcher and compiled fixture",
        "address": "checked Wasmi linker and address evidence",
        "rc": "checked native Host clone and drop evidence",
        "export": "checked native Wasmi export evidence",
        "output": "empty evidence directory",
    }
    for name, description in inputs.items():
        parser.add_argument(f"--{name}", type=Path, required=True, help=description)
    parser.add_argument("--runtime", type=Path, help="optional checked native VM probe for the exact fixture")
    parser.add_argument("--preflight", type=Path, help="optional checked export preflight for the exact fixture")
    parser.add_argument("--store-borrow", type=Path, help="optional checked Store RefCell evidence")
    parser.add_argument("--dynamic-admission", type=Path, help="optional checked Wasmi dynamic signature evidence")
    try:
        check(parser.parse_args())
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native x/2 invocation audit failed: {error}\n")
