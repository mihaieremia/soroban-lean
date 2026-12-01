#!/usr/bin/env python3
"""Extract and prove the pinned Stellar host's budget arithmetic."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
MODEL_SOURCE = "soroban-env-host/src/budget/model.rs"
DIMENSION_SOURCE = "soroban-env-host/src/budget/dimension.rs"
ENTRY = "soroban-env-host/src/budget.rs"
HOST_ERROR_SOURCE = "soroban-env-host/src/host/error.rs"
SOURCE_HASHES = {
    MODEL_SOURCE: "70c47d818a27c286180e758280590839971b0cb071f227d33f96f2e935bcc3c7",
    DIMENSION_SOURCE: "14d8a99a08a0844636e62d66a77e15d9a215929a65bc062777730f88ce532bfe",
    ENTRY: "2ce3d7ba5c0c1ad1593a4e76c2ab1b7d88d5aede0501e875dd99902f8346fe80",
    HOST_ERROR_SOURCE: "6d4fa87584f3dc60588f83ac2bc359f8b89f6ca2b89b6bbfc34a32f854155faa",
}
PROTOCOL_28_REVISION = "5061e9c40ce6fc74ade9b9b3b49465b0cf7fdccb"
PROTOCOL_28_SOURCE_HASHES = {
    **SOURCE_HASHES,
    ENTRY: "b341c6f2104379c435358bcdab1c9d6cb26c93cee2b43df872ddd46f3b3abc18",
}
OPAQUE_ITEMS = ("crate::host::error::DebugInfo", "crate::host::metered_clone", "crate::host::Host")
EXTERNAL_FUNCTIONS = {
    "alloc::rc::{impl core::ops::deref::Deref<T> for alloc::rc::Rc<T>}::deref",
    "core::cell::{core::cell::RefCell<T>}::try_borrow_mut",
    "core::cell::{impl core::ops::deref::DerefMut<T> for core::cell::RefMut<'_0, T>}::deref_mut",
    "core::cell::{impl core::ops::deref::Deref<T> for core::cell::RefMut<'_0, T>}::deref",
    "core::num::{u64}::saturating_mul",
    "core::option::{core::option::Option<T>}::ok_or_else",
    "soroban_env_common::error::{impl core::convert::From<("
    "stellar_xdr::generated::sc_error_type::ScErrorType, "
    "stellar_xdr::generated::sc_error_code::ScErrorCode)> for soroban_env_common::error::Error}::from",
    "soroban_env_common::error::{soroban_env_common::error::Error}::from_type_and_code",
}
EXTERNAL_TYPES = {
    "alloc::rc::Rc",
    "core::cell::RefCell",
    "core::cell::RefMut",
    "soroban_env_common::error::Error",
    "soroban_env_host::host::error::DebugInfo",
    "soroban_wasmi::engine::config::FuelCosts",
}
EVALUATE_METHOD = (
    "NativeBudget.Code.budget.model.MeteredCostComponent.Insts."
    "Soroban_env_hostBudgetModelHostCostModel.evaluate"
)
LIMIT_METHOD = "budget.dimension.BudgetDimension.check_budget_limit"
IMPL_CHARGE_METHOD = "budget.BudgetImpl.charge"
BULK_CHARGE_METHOD = "budget.Budget.bulk_charge"
OUTER_FUEL_METHOD = "budget.Budget.get_wasmi_fuel_remaining"
BORROW_MUT_METHOD = (
    "core.cell.RefCell.Insts.Soroban_env_hostHostErrorTryBorrowOrErr.try_borrow_mut_or_err"
)
METHODS = {
    EVALUATE_METHOD: (("evaluate_matches_host",), MODEL_SOURCE),
    "NativeBudget.Code.budget.dimension.BudgetDimension.get_cost_model": (
        ("get_cost_model_spec",), DIMENSION_SOURCE
    ),
    "NativeBudget.Code.budget.dimension.BudgetDimension.charge": (
        ("charge_normal_spec", "charge_shadow_spec"), DIMENSION_SOURCE
    ),
    f"NativeBudget.Code.{LIMIT_METHOD}": (
        ("check_budget_limit_spec",), DIMENSION_SOURCE
    ),
    f"NativeBudget.Code.{IMPL_CHARGE_METHOD}": (
        ("impl_charge_spec", "impl_charge_normal_projection", "impl_charge_meter_projection"), ENTRY
    ),
    f"NativeBudget.Code.{BORROW_MUT_METHOD}": (("try_borrow_mut_or_err_spec",), HOST_ERROR_SOURCE),
    f"NativeBudget.Code.{BULK_CHARGE_METHOD}": (("bulk_charge_result_projection",), ENTRY),
    f"NativeBudget.Code.{OUTER_FUEL_METHOD}": (("outer_fuel_result_projection",), ENTRY),
    "NativeBudget.Code.budget.BudgetImpl.get_wasmi_fuel_remaining": (
        ("get_wasmi_fuel_remaining_spec", "available_wasmi_fuel_matches_host"), ENTRY
    ),
    **{
        f"NativeBudget.Code.budget.model.ScaledU64.{method}":
            ((f"{method}_spec",), MODEL_SOURCE)
        for method in ("from_unscaled_u64", "unscale", "is_zero", "saturating_mul", "safe_div")
    },
    **{
        f"NativeBudget.Code.budget.dimension.BudgetDimension.{method}":
            ((f"{method}_spec",), DIMENSION_SOURCE)
        for method in ("get_remaining", "refund")
    },
}
WRAPPER = b"""
pub fn native_budget_evaluate(
    model: &MeteredCostComponent, iterations: u64, input: Option<u64>,
) -> Result<u64, HostError> {
    model::HostCostModel::evaluate(model, iterations, input)
}

pub fn native_budget_scale(value: u64, rhs: u64) -> (ScaledU64, u64, bool) {
    let scaled = ScaledU64::from_unscaled_u64(value);
    let divided = scaled.safe_div(rhs);
    (divided, divided.unscale(), divided.is_zero())
}

#[allow(dead_code)]
pub(crate) fn native_budget_remaining(dimension: &BudgetDimension) -> u64 {
    dimension.get_remaining()
}

#[allow(dead_code)]
pub(crate) fn native_budget_refund(dimension: &mut BudgetDimension, amount: u64) {
    dimension.refund(amount);
}

#[allow(dead_code)]
pub(crate) fn native_budget_charge(
    dimension: &mut BudgetDimension,
    ty: ContractCostType,
    iterations: u64,
    input: Option<u64>,
    is_cpu: bool,
    is_shadow: bool,
) -> Result<u64, HostError> {
    dimension.charge(ty, iterations, input, IsCpu(is_cpu), IsShadowMode(is_shadow))
}

#[allow(dead_code)]
pub(crate) fn native_budget_check_limit(
    dimension: &BudgetDimension, is_shadow: bool,
) -> Result<(), HostError> {
    dimension.check_budget_limit(IsShadowMode(is_shadow))
}

#[allow(dead_code)]
pub(crate) fn native_budget_impl_charge(
    implementation: &mut BudgetImpl,
    ty: ContractCostType,
    iterations: u64,
    input: Option<u64>,
) -> Result<(), HostError> {
    implementation.charge(ty, iterations, input)
}

#[allow(dead_code)]
pub(crate) fn native_budget_bulk_charge(
    receiver: &Budget,
    ty: ContractCostType,
    iterations: u64,
    input: Option<u64>,
) -> Result<(), HostError> {
    receiver.bulk_charge(ty, iterations, input)
}

#[allow(dead_code)]
pub(crate) fn native_budget_fuel(implementation: &BudgetImpl) -> Result<u64, HostError> {
    implementation.get_wasmi_fuel_remaining()
}

#[allow(dead_code)]
pub(crate) fn native_budget_outer_fuel(cell: &Budget) -> Result<u64, HostError> {
    cell.get_wasmi_fuel_remaining()
}
"""


def digest(data):
    return hashlib.sha256(data).hexdigest()


def archive_host(checkout, revision, directory, source_hashes):
    directory.mkdir(parents=True)
    with tempfile.TemporaryFile() as archive:
        subprocess.run(
            ["git", "-C", str(checkout), "archive", "--format=tar", revision],
            stdout=archive, check=True,
        )
        archive.seek(0)
        subprocess.run(["tar", "-xf", "-", "-C", str(directory)], stdin=archive, check=True)
    for source, expected in source_hashes.items():
        if digest((directory / source).read_bytes()) != expected:
            raise ValueError(f"unexpected file hash for {revision}:{source}")

    # Charon's root filter cannot select a Rust impl directly.
    with (directory / ENTRY).open("ab") as entry:
        entry.write(b"\n" + WRAPPER)


def check(args):
    protocol = getattr(args, "protocol", 30)
    if protocol == 28:
        revision = PROTOCOL_28_REVISION
        source_hashes = PROTOCOL_28_SOURCE_HASHES
    elif protocol == 30:
        inventory = json.loads((ROOT / "coverage/protocol-30.json").read_text())
        revision = inventory["host_revision"]
        source_hashes = SOURCE_HASHES
    else:
        raise ValueError(f"unreviewed budget protocol: {protocol}")
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty output directory: {output}")

    native = output / "source"
    archive_host(args.host, revision, native, source_hashes)
    extraction = output / "proof"
    command = [
        sys.executable, str(ROOT / "scripts/extract.py"),
        "--manifest", str(native / "Cargo.toml"),
        "--output", str(extraction),
        "--name", "NativeBudget",
        "--root", "crate::budget::native_budget_evaluate",
        "--root", "crate::budget::native_budget_scale",
        "--root", "crate::budget::native_budget_remaining",
        "--root", "crate::budget::native_budget_refund",
        "--root", "crate::budget::native_budget_charge",
        "--root", "crate::budget::native_budget_check_limit",
        "--root", "crate::budget::native_budget_impl_charge",
        "--root", "crate::budget::native_budget_bulk_charge",
        "--root", "crate::budget::native_budget_fuel",
        "--root", "crate::budget::native_budget_outer_fuel",
        "--cargo-arg=-p", "--cargo-arg=soroban-env-host", "--cargo-arg=--lib",
        "--cargo-arg=--locked",
        "--bridge", str(ROOT / "examples/native-budget/Bridge.lean"),
        "--external-models", str(ROOT / "examples/native-budget/SourceModels"),
        "--annotate-lean-bool-binding", LIMIT_METHOD, "over_limit",
        "--specialize-lean-mut-borrows", IMPL_CHARGE_METHOD,
        "--specialize-lean-refcell-borrows", BORROW_MUT_METHOD, BULK_CHARGE_METHOD, OUTER_FUEL_METHOD,
        "--check",
    ]
    for item in OPAQUE_ITEMS:
        command.extend(("--opaque", item))
    theorems = [
        f"NativeBudget.Bridge.{theorem}"
        for names, _ in METHODS.values() for theorem in names
    ]
    lifecycle_theorems = [
        f"NativeBudget.Bridge.{theorem}"
        for theorem in ("bulk_charge_contended_cell", "bulk_charge_releases_and_writes_back", "bulk_charge_meter_projection")
    ]
    for theorem in theorems + lifecycle_theorems:
        command.extend(("--theorem", theorem))
    for flag in ("charon", "aeneas", "aeneas_library"):
        value = getattr(args, flag)
        if value is not None:
            command.extend((f"--{flag.replace('_', '-')}", str(value.resolve())))
    subprocess.run(command, check=True, env={**os.environ, "GIT_REVISION": revision})

    evidence = json.loads((extraction / "extraction.json").read_text())
    if not set(theorems + lifecycle_theorems) <= set(evidence["checked_theorems"]):
        raise ValueError("extraction did not audit all requested budget theorems")
    entry_hash = digest((native / ENTRY).read_bytes())
    for source, expected in {**source_hashes, ENTRY: entry_hash}.items():
        if evidence["translated_local_sources_sha256"].get(source) != expected:
            raise ValueError(f"extraction did not use the pinned native source: {source}")

    translation = json.loads((extraction / "translation.json").read_text())
    translated = {
        function["lean_name"]: function.get("source", {}).get("file")
        for function in translation["functions"]
        if function.get("is_local") and not function.get("is_opaque")
    }
    if translation["crate"] != "soroban_env_host" or any(
        translated.get(method) != source for method, (_, source) in METHODS.items()
    ):
        raise ValueError("the original native budget methods were not translated")
    external_functions = {
        function["rust_name"] for function in translation["functions"] if function["is_opaque"]
    }
    if external_functions != EXTERNAL_FUNCTIONS:
        raise ValueError(f"unexpected external Rust functions: {external_functions}")
    external_types = {
        item["rust_name"] for item in translation["types"]
        if item["lean_file"] == "NativeBudget/Code/TypesExternal_Template.lean"
    }
    if external_types != EXTERNAL_TYPES:
        raise ValueError(f"unexpected external Rust types: {external_types}")
    if evidence["opaque_items"] != list(OPAQUE_ITEMS) or set(evidence["external_models_sha256"]) != {
        "NativeBudget/Code/FunsExternal.lean", "NativeBudget/Code/TypesExternal.lean"
    }:
        raise ValueError("the extraction dependencies differ from the budget proof boundary")
    annotation = evidence["lean_bool_binding_annotation"]
    functions = (extraction / "NativeBudget/Code/Funs.lean").read_bytes()
    refcell = evidence["lean_refcell_borrow_specialization"]
    if (
        refcell["helper"] != BORROW_MUT_METHOD or refcell["caller"] != BULK_CHARGE_METHOD
        or refcell.get("additional_callers") != [OUTER_FUEL_METHOD]
        or digest(functions) != refcell["specialized_functions_sha256"]
    ):
        raise ValueError("expected generated RefCell borrow adapters")
    for writeback, adapter, original, count in (
        ("  let (r1, _) ←\n    core.result.Result.", "map_err_refmut\n", "map_err\n", 1),
        ("  let (cf, _) ← core.result.Result.Insts.CoreOpsTry.", "branch_mut r\n", "branch r\n", 2),
    ):
        rewritten = (writeback + adapter).encode()
        if functions.count(rewritten) != count:
            raise ValueError(f"expected {count} generated RefCell adapter calls to {adapter.strip()}")
        functions = functions.replace(rewritten, (writeback + original).encode())
    if digest(functions) != refcell["input_functions_sha256"]:
        raise ValueError("RefCell adapters changed unexpected generated code")
    specialization = evidence["lean_mut_borrow_specialization"]
    callees = ["core.option.Option.ok_or_else", "core.result.Result.Insts.CoreOpsTry.branch"]
    if (
        specialization["function"] != IMPL_CHARGE_METHOD
        or specialization["callees"] != callees
        or digest(functions) != specialization["specialized_functions_sha256"]
    ):
        raise ValueError("expected two mutable call-site specializations in the generated charge")
    for callee in callees:
        function = callee.encode()
        specialized = function + b"_mut"
        if functions.count(specialized) != 1:
            raise ValueError(f"expected one mutable call to {callee}")
        functions = functions.replace(specialized, function)
    if digest(functions) != specialization["input_functions_sha256"]:
        raise ValueError("mutable borrow specialization changed unexpected generated code")
    annotated = "\n  let over_limit : _root_.Bool ←\n".encode()
    original = "\n  let over_limit ←\n".encode()
    if (
        annotation["function"] != LIMIT_METHOD or annotation["binding"] != "over_limit"
        or functions.count(annotated) != 1
        or digest(functions) != annotation["annotated_functions_sha256"]
        or digest(functions.replace(annotated, original)) != annotation["raw_functions_sha256"]
    ):
        raise ValueError("expected one Bool annotation in the generated budget limit check")

    report = {
        "scope": "pinned-rust-native-method-model",
        "protocol": protocol,
        "host_revision": revision,
        "upstream_sources_sha256": source_hashes,
        "extraction_entry": ENTRY,
        "extraction_entry_sha256": entry_hash,
        "checked_theorems": theorems + lifecycle_theorems,
        "translated_methods": list(METHODS),
        "external_functions": sorted(external_functions),
        "external_types": sorted(external_types),
        "external_models_sha256": evidence["external_models_sha256"],
        "lean_bool_binding_annotation": annotation,
        "lean_mut_borrow_specialization": specialization,
        "refcell": {
            "scope": "native-return-projection-and-modeled-lifecycle",
            "specialization": refcell,
            "modeled_lifecycle_theorems": lifecycle_theorems,
        },
        "extraction_report": "proof/extraction.json",
    }
    report_path = output / "native-budget.json"
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    print(report_path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--protocol", type=int, choices=(28, 30), default=30)
    parser.add_argument("--host", type=Path, required=True, help="checkout with the pinned host commit")
    parser.add_argument("--output", type=Path, required=True, help="empty evidence directory")
    parser.add_argument("--charon", type=Path)
    parser.add_argument("--aeneas", type=Path)
    parser.add_argument("--aeneas-library", type=Path, help="local Aeneas backends/lean checkout")
    args = parser.parse_args()
    try:
        check(args)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native budget extraction failed: {error}\n")


if __name__ == "__main__":
    main()
