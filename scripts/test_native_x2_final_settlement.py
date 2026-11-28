#!/usr/bin/env python3
"""Compose checked x/2 receipts with the native export settlement and return."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

from test_native_dispatch_x2 import DEPENDENCIES, ROOT, audit_composition, digest


EXAMPLE = ROOT / "examples/native-dispatch-x2/FinalSettlement.lean"
EXPORT_EXAMPLE = ROOT / "examples/native-wasmi-export"
NAME = "NativeDispatchX2.FinalSettlement"
THEOREMS = [f"{NAME}.{name}" for name in (
    "finish_disabled", "finish_charge_failure", "finish_charge_success",
    "accepted_settlement_effects", "admitted_dispatch_uses_refilled_store",
    "dispatch_then_return", "dispatch_then_propagate_host_error", "finish_pending_version",
    "dispatch_then_charge_failure",
)]
NEEDED_DISPATCH_THEOREMS = {
    "NativeDispatchX2.run_refills_from_charged_cell",
    "NativeDispatchX2.settlementCharge_matches",
    "NativeDispatchX2.extracted_dispatcher_matches",
}
NEEDED_EXPORT_THEOREMS = {
    "NativeWasmiExport.dynamic_write_preserves_word",
    "NativeWasmiExport.settlement_failure_overrides",
    "NativeWasmiExport.accepts_written_i64",
    "NativeWasmiExport.forwards_host_trap",
}
PROOF_DEPENDENCIES = (
    "wire/proof", "wire/value-abi/proof", "errors/proof", "fuel/proof",
    "fuel/wasmi/proof", "charge/refcell/native-budget/proof", "dispatcher/proof", "fuel-error/proof",
)
EXPORT_MODULES = ("TypesExternal", "Types", "FunsExternal", "Funs")


def require_report(path, inventory, theorems):
    report = json.loads(path.read_text())
    if (report["host_revision"], report["protocol"]) != (inventory["host_revision"], inventory["protocol"]):
        raise ValueError(f"component protocol pin differs: {path}")
    if not theorems <= set(report["checked_theorems"]):
        raise ValueError(f"missing checked theorem in {path}")
    return report


def verify_inputs(args, inventory):
    dispatch = args.dispatch_evidence.resolve()
    export = args.export_evidence.resolve()
    dispatch_report = dispatch / "native-dispatch-x2.json"
    export_report = export / "native-wasmi-export.json"
    native = require_report(dispatch_report, inventory, NEEDED_DISPATCH_THEOREMS)
    boundary = require_report(export_report, inventory, NEEDED_EXPORT_THEOREMS)
    for name, (_, filename, _) in DEPENDENCIES.items():
        relative = f"{name}/{filename}"
        if digest(dispatch / relative) != native["component_reports_sha256"].get(relative):
            raise ValueError(f"changed dependency report: {relative}")
    if boundary["bridge_lean_sha256"] != digest(EXPORT_EXAMPLE / "Bridge.lean"):
        raise ValueError("the checked export bridge differs from the local source")
    for name in EXPORT_MODULES:
        relative = f"NativeWasmiExport/Code/{name}.lean"
        if digest(export / "proof" / relative) != boundary["generated_lean_sha256"].get(relative):
            raise ValueError(f"changed export source: {relative}")
        if name.endswith("External") and digest(EXPORT_EXAMPLE / f"{name}.lean") != boundary["generated_lean_sha256"][relative]:
            raise ValueError(f"the checked export source model differs from the local source: {name}")
    return dispatch, export, {"dispatch": digest(dispatch_report), "export": digest(export_report)}


def build_composition(dispatch, export, composition):
    sources, _ = audit_composition(dispatch, composition, None)
    paths = [composition, *(dispatch / path / ".lake/build/lib/lean" for path in PROOF_DEPENDENCIES)]
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, paths))}
    cwd = dispatch / "ledger/ledger/proof"
    modules = {
        **{f"NativeWasmiExport.Code.{name}": export / "proof/NativeWasmiExport/Code" / f"{name}.lean"
           for name in EXPORT_MODULES},
        "NativeWasmiExport": EXPORT_EXAMPLE / "Bridge.lean",
        NAME: EXAMPLE,
    }
    for name, source in modules.items():
        target = composition / f"{name.replace('.', '/')}.lean"
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, target)
        subprocess.run(
            ["lake", "env", "lean", f"--root={composition}", "-o", target.with_suffix(".olean"), target],
            cwd=cwd, env=env, check=True,
        )
    return sources | {name: digest(source) for name, source in modules.items()}


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty evidence directory: {output}")
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_text())
    dispatch, export, dependencies = verify_inputs(args, inventory)
    audits = [line.removeprefix("#audit_soroban_theorem ") for line in EXAMPLE.read_text().splitlines()
              if line.startswith("#audit_soroban_theorem ")]
    if audits != THEOREMS:
        raise ValueError("the final settlement proof audits changed")
    source_hashes = build_composition(dispatch, export, output / "composition")
    report = output / "native-x2-final-settlement.json"
    report.write_text(json.dumps({
        "scope": "pinned-x/2-final-store-settlement-and-export-outcome",
        "protocol": inventory["protocol"],
        "host_revision": inventory["host_revision"],
        "component_reports_sha256": dependencies,
        "compiled_proof_sources_sha256": source_hashes,
        "checked_theorems": audits,
        "boundaries": [
            "The terminal store and budget cell are the ones supplied to the checked native settlement relation",
            "The direct x/2 composition assumes no debit or budget-cell update between dispatcher exit and final settlement",
            "First store borrowing, arbitrary Wasm continuation and trap downcast, diagnostics, and relative object conversion remain interfaces",
        ],
    }, indent=2) + "\n")
    print(report)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("dispatch-evidence", "export-evidence", "output"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    try:
        check(parser.parse_args())
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native x/2 final settlement audit failed: {error}\n")


if __name__ == "__main__":
    main()
