#!/usr/bin/env python3
"""Replay the pinned U256 ABI with shared native dispatch entry and refill proofs."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

import test_native_u256_abi as abi


ROOT = abi.ROOT
EXAMPLES = ROOT / "examples"
BRIDGE = EXAMPLES / "native-u256-dispatch/Bridge.lean"
NAME = "NativeU256Dispatch"
THEOREMS = tuple(f"{NAME}.{name}" for name in (
    "guard_at_protocol30", "guard_rejects_nullable", "classify_erases", "classify_host_error",
    "classify_return_trap", "recover_admitted_caller", "guard_failure_skips_metering",
    "entry_failure_stops", "run_after_entry", "finish_abort_skips_refill", "finish_reads_live_cell",
    "run_admitted_reads_post_body_budget",
))
EXTRA_SOURCES = {
    "soroban-env-common/src/vmcaller_env.rs": "ea4fba3d54f89bdaacb93ba6132955f6b9fb4d78e4d07890adee5cdb6f6da1d8",
    "soroban-env-host/src/vm/fuel_refillable.rs": "b8e65b7971534028a2e4f2e865653cee23252a4b750ba5c9da35071b7b1cb110",
    "soroban-env-host/src/host/num.rs": "db5c486082fc7c58daba77fb9690801c6e68601b3db7a6a2de9ed04590327d3a",
}
COMPONENTS = {
    "fuel/native-fuel-settlement.json": (
        "NativeFuelSettlement.Linked.settleWithRefCell_refines",
        "NativeFuelSettlement.Refill.caller_refill",
    ),
    "fuel/wasmi/native-wasmi-fuel.json": (
        "NativeWasmiFuel.Bridge.caller_reset_fuel_matches",
        "NativeWasmiFuel.Bridge.caller_add_fuel_matches",
    ),
    "charge/native-dispatch-charge.json": ("NativeBudget.DispatchCharge.matches_native_outer_result",),
    "fuel-error/native-dispatch-fuel-error.json": ("NativeDispatchFuelError.fuel_error_trap_payload",),
    "errors/native-dispatch-errors.json": ("NativeDispatchErrors.augment_then_escalate_preserves_type_code",),
}
SHARED_REPLAY = {
    "NativeDispatchX2/FuelSettlement": EXAMPLES / "native-fuel-settlement/Linked.lean",
    "NativeDispatchX2/FuelRefill": EXAMPLES / "native-fuel-settlement/Refill.lean",
    "NativeDispatchX2/Metering": EXAMPLES / "native-dispatch-x2/Metering.lean",
}
ROOT_SYMBOLS = {
    "i/n": "soroban_env_host::vm::dispatch::u256_add",
    "i/H": "soroban_env_host::vm::dispatch::u256_checked_add",
}


def read_json(path):
    return json.loads(path.read_text())


def require_digest(path, expected):
    if abi.digest(path) != expected:
        raise ValueError(f"evidence digest changed: {path}")


def verify_abi(directory):
    report_path = directory / "native-u256-abi.json"
    report = read_json(report_path)
    if (report["host_revision"] != abi.REVISION or report["reviewed_bodies_sha256"] != abi.REVIEWED or
            report["source_sha256"] != abi.SOURCES or set(report["imports"]) != set(ROOT_SYMBOLS) or
            tuple(report["checked_theorems"]) != abi.THEOREMS):
        raise ValueError("the U256 evidence does not match the pinned ABI checker")
    for key, path in {
        "llbc_sha256": directory / "abi.llbc",
        "llbc_text_sha256": directory / "abi.llbc.txt",
        "bridge_sha256": abi.EXAMPLE / "Bridge.lean",
        "generated_lean_sha256": directory / "lean/NativeU256Abi/Reviewed.lean",
        "typed_host_report_sha256": directory / "typed-host/native-u256-host.json",
    }.items():
        require_digest(path, report[key])
    for filename, expected in (abi.SOURCES | EXTRA_SOURCES).items():
        require_digest(directory / "source" / filename, expected)
    typed = read_json(directory / "typed-host/native-u256-host.json")
    require_digest(EXAMPLES / "native-u256-host/Bridge.lean", typed["bridge_sha256"])
    for filename, expected in typed["supporting_reports_sha256"].items():
        require_digest(directory / "typed-host" / filename, expected)

    bodies = abi.reviewed_bodies((directory / "abi.llbc.txt").read_text())
    for wire, symbol in ROOT_SYMBOLS.items():
        body = bodies[symbol]
        declared = re.findall(r"check_protocol_version_lower_bound[^\n]*const (\d+)u32", body)
        if declared != (["26"] if wire == "i/H" else []) or "check_protocol_version_upper_bound" in body:
            raise ValueError(f"unexpected protocol guards in {wire}")
        first = body.index("return_fuel_to_host")
        admission = body.index("ContractCostType::DispatchHostFunction")
        recovered = body.index(" = try_mut<")
        refilled = body.index(" = add_fuel_to_vm<")
        if not first < admission < recovered < refilled or "vmcaller = VmCaller" not in body:
            raise ValueError(f"unexpected native entry, recovery or refill in {wire}")
    return report_path


def verify_components(directory):
    parent_path = directory / "native-dispatch-x2.json"
    parent = read_json(parent_path)
    if (parent["host_revision"] != abi.REVISION or parent["protocol"] != 30 or
            "NativeDispatchX2.extracted_dispatcher_matches" not in parent["checked_theorems"]):
        raise ValueError("the shared dispatch evidence is not the checked protocol-30 package")
    reports = {parent_path.name: abi.digest(parent_path)}
    for filename, needed in COMPONENTS.items():
        path = directory / filename
        require_digest(path, parent["component_reports_sha256"][filename])
        data = read_json(path)
        if data["host_revision"] != abi.REVISION or not set(needed) <= set(data["checked_theorems"]):
            raise ValueError(f"the shared dispatch package did not audit {filename}")
        reports[filename] = abi.digest(path)
    for name, source in SHARED_REPLAY.items():
        require_digest(source, parent["proof_sources_sha256"][name.rsplit("/", 1)[-1]])
    charge = read_json(directory / "charge/native-dispatch-charge.json")
    require_digest(EXAMPLES / "native-dispatch-charge/Bridge.lean", charge["bridge_sha256"])
    require_digest(directory / "charge/refcell/native-budget/proof/NativeBudget/DispatchChargeMir.lean",
                   charge["generated_lean_sha256"])
    return reports


def replay(output, abi_evidence, dispatch_evidence):
    composition = output / "composition"
    typed = abi_evidence / "typed-host/proof"
    search_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=typed, text=True).strip()
    dependency_paths = [dispatch_evidence / name / ".lake/build/lib/lean" for name in (
        "fuel/proof", "fuel/wasmi/proof", "fuel-error/proof",
    )]
    env = {**os.environ, "LEAN_PATH": os.pathsep.join((str(composition), search_path, *map(str, dependency_paths)))}
    # Lean resolves a module prefix from one path entry. Keep the new charge
    # modules in the same prefix as the existing ABI's authoritative budget.
    shutil.copytree(typed / ".lake/build/lib/lean/NativeBudget", composition / "NativeBudget")
    sources = {
        "NativeBudget/DispatchChargeMir":
            dispatch_evidence / "charge/refcell/native-budget/proof/NativeBudget/DispatchChargeMir.lean",
        "NativeBudget/DispatchCharge": EXAMPLES / "native-dispatch-charge/Bridge.lean",
        **SHARED_REPLAY,
        "NativeU256Abi/Reviewed": abi_evidence / "lean/NativeU256Abi/Reviewed.lean",
        "NativeU256Abi": abi.EXAMPLE / "Bridge.lean",
        NAME: BRIDGE,
    }
    for name, source in sources.items():
        deployed = composition / f"{name}.lean"
        deployed.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, deployed)
        subprocess.run(["lean", f"--root={composition}", "-o", deployed.with_suffix(".olean"), deployed],
                       cwd=typed, env=env, check=True)
    return {name: abi.digest(source) for name, source in sources.items()}


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty evidence directory: {output}")
    theorem_lines = tuple(
        line.removeprefix("#audit_soroban_theorem ") for line in BRIDGE.read_text().splitlines()
        if line.startswith("#audit_soroban_theorem ")
    )
    if theorem_lines != THEOREMS:
        raise ValueError("the dispatcher proof audit list changed")
    abi_evidence, dispatch_evidence = args.abi_evidence.resolve(), args.dispatch_evidence.resolve()
    abi_report = verify_abi(abi_evidence)
    shared_reports = verify_components(dispatch_evidence)
    proofs = replay(output, abi_evidence, dispatch_evidence)
    report = output / "native-u256-dispatch.json"
    report.write_text(json.dumps({
        "scope": "pinned-u256-add-dispatch-entry-and-live-cell-refill",
        "protocol": 30,
        "host_revision": abi.REVISION,
        "imports": ROOT_SYMBOLS,
        "abi_report_sha256": abi.digest(abi_report),
        "shared_dispatch_reports_sha256": shared_reports,
        "wrapper_sources_sha256": EXTRA_SOURCES,
        "proof_sources_sha256": proofs,
        "checked_theorems": THEOREMS,
        "boundaries": [
            "Protocol guard takes the projected live ledger read. Proofs use protocol 30 for successful admission.",
            "The wrapper starts with the live Wasmi Caller after import selection and any block fuel debit.",
            "Tracing and diagnostics are disabled. Host error observation retains its type and code.",
            "Host and current-frame effects use the earlier audited U256 ABI projection on a single shared budget cell.",
            "The wrapper ends after restoring fuel to the caller. Outer invocation settlement is separate.",
        ],
    }, indent=2) + "\n")
    print(report)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("abi-evidence", "dispatch-evidence", "output"):
        parser.add_argument(f"--{name}", required=True, type=Path)
    try:
        check(parser.parse_args())
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native U256 dispatcher audit failed: {error}\n")


if __name__ == "__main__":
    main()
