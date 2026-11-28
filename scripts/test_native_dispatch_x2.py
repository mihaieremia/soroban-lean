#!/usr/bin/env python3
"""Compose the pinned caller, budget, and ledger paths for Protocol 30 import x/2."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from test_native_wasmi_fuel import verify_archive, verify_fixture_prefix
from wasm_lean import write_artifact_module


ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = ROOT / "examples"
DEPENDENCIES = {
    "ledger": ("test_native_ledger_shared_borrow.py", "native-ledger-shared-borrow.json", (
        "NativeLedgerContext.SharedBorrow.version_import_matches_native",
        "NativeLedgerContext.SharedBorrow.readWith_preserves_cell",
    )),
    "wire": ("test_native_dispatch_u32_wire.py", "native-dispatch-u32-wire.json", (
        "NativeDispatchU32.Linked.x2_return_uses_native_integrity",
    )),
    "errors": ("test_native_dispatch_errors.py", "native-dispatch-errors.json", (
        "NativeDispatchErrors.augment_preserves_result",
        "NativeDispatchErrors.augment_then_escalate_preserves_type_code",
    )),
    "fuel": ("test_native_fuel_settlement.py", "native-fuel-settlement.json", (
        "NativeFuelSettlement.Linked.settleWithRefCell_refines",
        "NativeFuelSettlement.Refill.caller_refill",
    )),
    "dispatcher": ("test_native_dispatch_control.py", "native-dispatch-control.json", (
        "NativeDispatchControl.version_metered",
    )),
    "fuel-error": ("test_native_dispatch_fuel_error.py", "native-dispatch-fuel-error.json", (
        "NativeDispatchFuelError.fuel_metering_disabled",
        "NativeDispatchFuelError.out_of_fuel",
    )),
    "charge": ("test_native_dispatch_charge.py", "native-dispatch-charge.json", (
        "NativeBudget.DispatchCharge.matches_native_outer_result",
        "NativeBudget.DispatchCharge.matches_modeled_charge",
    )),
}
LINKER = ("test_native_linker_x2.py", "native-linker-x2.json", (
    "NativeLinkerX2.protocol_version_import_matches",
))
THEOREMS = (
    "NativeDispatchX2.prepareResult_matches",
    "NativeDispatchX2.run_stops_on_entry_error",
    "NativeDispatchX2.run_after_entry",
    "NativeDispatchX2.run_refills_from_charged_cell",
    "NativeDispatchX2.settlementCharge_matches",
    "NativeDispatchX2.run_matches_modeled",
    "NativeDispatchX2.wrapFuelError_matches",
    "NativeDispatchX2.run_disabled_metering",
    "NativeDispatchX2.extracted_dispatcher_matches",
    "NativeDispatchX2.call_ledger_version",
    "NativeDispatchX2.native_ledger_version_call",
    "NativeDispatchX2.block_and_dispatch_matches",
)
ARTIFACT_THEOREM = "NativeDispatchX2.fixture_native_result"
BLOCK_ARTIFACT_THEOREM = "NativeDispatchX2.fixture_block_native_result"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def audit_composition(output, composition, wasm, compiled_prefix=None):
    # Use the ledger package's Lake environment for the pinned Lean and Aeneas
    # dependencies. Load each original extraction's objects under its own prefix.
    ledger = output / "ledger/ledger/proof"
    # Recompile the linked fuel proofs against the exact budget package used by
    # DispatchCharge so the composition has one NativeBudget definition set.
    imports = [output / directory / ".lake/build/lib/lean" for directory in
               ("wire/proof", "wire/value-abi/proof", "errors/proof", "fuel/proof",
                "fuel/wasmi/proof", "charge/refcell/native-budget/proof",
                "dispatcher/proof", "fuel-error/proof")]
    if wasm is not None:
        if compiled_prefix is None:
            raise ValueError("the exact fixture needs a checked Wasmi block charge")
        imports.append(output / "linker/proof/.lake/build/lib/lean")
    module_dir = composition / "NativeDispatchX2"
    module_dir.mkdir(parents=True)
    search_path = os.pathsep.join(str(path) for path in (composition, *imports))
    env = {**os.environ, "LEAN_PATH": search_path}
    proofs = {
        "Wire": EXAMPLES / "native-dispatch-u32-wire/Linked.lean",
        "Result": EXAMPLES / "native-dispatch-x2/Result.lean",
        "FuelSettlement": EXAMPLES / "native-fuel-settlement/Linked.lean",
        "FuelRefill": EXAMPLES / "native-fuel-settlement/Refill.lean",
        "Metering": EXAMPLES / "native-dispatch-x2/Metering.lean",
        "Execution": EXAMPLES / "native-dispatch-x2/Execution.lean",
        "Model": EXAMPLES / "native-dispatch-x2/Model.lean",
        "Dispatcher": EXAMPLES / "native-dispatch-x2/Dispatcher.lean",
        "VmCall": EXAMPLES / "native-dispatch-x2/VmCall.lean",
        "Prefix": EXAMPLES / "native-dispatch-x2/Prefix.lean",
    }
    artifact = None
    if wasm is not None:
        artifact = write_artifact_module(wasm, composition, "NativeDispatchX2", "ArtifactBytes")
        proofs["ArtifactBytes"] = composition / artifact["file"]
        proofs["ArtifactCall"] = EXAMPLES / "native-dispatch-x2/ArtifactCall.lean"
        amount = compiled_prefix["observed_instructions"][0][1]
        calibration = module_dir / "BlockEvidence.lean"
        calibration.write_text(
            "import NativeDispatchX2.ArtifactCall\n\n"
            f"example : NativeDispatchX2.fixtureBlockCharge = {amount} := rfl\n"
        )
        proofs["BlockEvidence"] = calibration
    for name, source in proofs.items():
        destination = module_dir / f"{name}.lean"
        if source != destination:
            shutil.copyfile(source, destination)
        subprocess.run(["lake", "env", "lean", f"--root={composition}",
                        "-o", str(destination.with_suffix(".olean")), str(destination)],
                       cwd=ledger, env=env, check=True)

    return {name: digest(path) for name, path in proofs.items()}, artifact


def check(args):
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_text())
    revision = inventory["host_revision"]
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty output directory: {output}")
    shared_args = [
        "--host", str(args.host.resolve()), "--charon", str(args.charon.resolve()),
        "--aeneas", str(args.aeneas.resolve()), "--aeneas-library", str(args.aeneas_library.resolve()),
    ]
    dependencies = dict(DEPENDENCIES)
    if args.check_fixture:
        dependencies["linker"] = LINKER
    dependency_args = {
        "linker": ["--engine", str(args.crate.resolve())],
        "fuel": ["--crate", str(args.crate.resolve())],
        "fuel-error": ["--engine", str(args.crate.resolve()), "--crate", str(args.wasmi_core.resolve()),
                       "--xdr", str(args.xdr.resolve())],
    }
    reports = {}
    wasm = None
    for name, (script, filename, required) in dependencies.items():
        path = output / name
        subprocess.run([sys.executable, str(ROOT / "scripts" / script),
                        *shared_args, *dependency_args.get(name, []), "--output", str(path)], check=True)
        report = path / filename
        data = json.loads(report.read_text())
        if name == "dispatcher":
            extraction = path / data["extraction"]["file"]
            if digest(extraction) != data["extraction"]["sha256"]:
                raise ValueError("the dispatcher extraction report changed")
            checked = json.loads(extraction.read_text())["checked_theorems"]
        else:
            checked = data["checked_theorems"]
        if data["host_revision"] != revision or not set(required) <= set(checked):
            raise ValueError(f"the dependency did not audit the pinned x/2 theorems: {name}")
        reports[report.relative_to(output).as_posix()] = digest(report)
        if name == "fuel":
            counter_report = path / "wasmi/native-wasmi-fuel.json"
            counters = json.loads(counter_report.read_text())
            if (counters["host_revision"] != revision or "NativeWasmiFuel.Bridge.consume_fuel_projects"
                    not in counters["checked_theorems"]):
                raise ValueError("the Wasmi fuel package did not audit the block charge")
            reports[counter_report.relative_to(output).as_posix()] = digest(counter_report)
        if name == "linker":
            wasm_file = path / "fixtures/valid.wasm"
            wasm = wasm_file.read_bytes()
            if sha256(wasm).hexdigest() != data["native_probe"]["fixture_sha256"]["valid.wasm"]:
                raise ValueError("the Wasm artifact changed after the native linker probe")

    compiled_prefix = None
    if wasm is not None:
        compiled_prefix = verify_fixture_prefix(
            args.host, args.crate, wasm, inventory, verify_archive(args, inventory), output,
        )
    proof_sources, artifact = audit_composition(output, output / "composition", wasm, compiled_prefix)
    report = {
        "scope": "pinned-x/2-dispatcher-and-wasm-call",
        "protocol": inventory["protocol"],
        "host_revision": revision,
        "checked_theorems": list(THEOREMS),
        "component_reports_sha256": reports,
        "proof_sources_sha256": proof_sources,
        "boundaries": [
            "normal return and the reviewed live shared-borrow cell interpretation",
            "Host's inherited value-integrity default and canonical U32 return",
            "diagnostics disabled and preservation of the boxed trap payload",
            "enabled metering and an idle initial budget cell for metered agreement",
            "the extracted dispatcher represents the caller and cloned Host through the reviewed state projection",
            "the Wasm call theorem assumes decoded import selection and starts with the fuel at dispatcher entry",
            "the block theorem starts at ConsumeFuel with the supplied Wasmi counter and ends before final invocation settlement",
        ],
    }
    if artifact is not None:
        report["ledger_version_prefix"] = compiled_prefix
        (output / "contract.wasm").write_bytes(wasm)
        report["checked_theorems"].extend((ARTIFACT_THEOREM, BLOCK_ARTIFACT_THEOREM))
        report["artifact"] = {
            **artifact,
            "file": f"composition/{artifact['file']}",
            "wasm_file": "contract.wasm",
            "theorem": ARTIFACT_THEOREM,
            "block_theorem": BLOCK_ARTIFACT_THEOREM,
        }
    destination = output / "native-dispatch-x2.json"
    destination.write_text(json.dumps(report, indent=2) + "\n")
    print(destination)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    inputs = {
        "host": "checkout containing the pinned rs-soroban-env revision",
        "crate": "pinned soroban-wasmi crate archive",
        "wasmi-core": "pinned wasmi_core crate archive",
        "xdr": "pinned stellar-xdr crate archive",
        "output": "empty evidence directory",
        "charon": "Charon executable",
        "aeneas": "Aeneas executable",
        "aeneas-library": "Aeneas release's backends/lean directory",
    }
    for name, description in inputs.items():
        parser.add_argument(f"--{name}", type=Path, required=True, help=description)
    parser.add_argument("--check-fixture", action="store_true",
                        help="also build the fixture with wat2wasm and audit the exact bytes used by the native linker")
    try:
        check(parser.parse_args())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native x/2 composition audit failed: {error}\n")


if __name__ == "__main__":
    main()
