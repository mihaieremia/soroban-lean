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
SOURCE = "soroban-env-host/src/budget/model.rs"
SOURCE_SHA256 = "70c47d818a27c286180e758280590839971b0cb071f227d33f96f2e935bcc3c7"
OPAQUE_ERROR = "crate::host::error::HostError"
EXTERNAL_MULTIPLY = "core::num::{u64}::saturating_mul"
EVALUATE_METHOD = (
    "NativeBudget.Code.budget.model.MeteredCostComponent.Insts."
    "Soroban_env_hostBudgetModelHostCostModel.evaluate"
)
METHODS = {
    EVALUATE_METHOD: "NativeBudget.Bridge.evaluate_matches_host",
    **{
        f"NativeBudget.Code.budget.model.ScaledU64.{method}":
            f"NativeBudget.Bridge.{method}_spec"
        for method in ("from_unscaled_u64", "unscale", "is_zero", "saturating_mul", "safe_div")
    },
}
ENTRY = "soroban-env-host/src/budget.rs"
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
"""


def digest(data):
    return hashlib.sha256(data).hexdigest()


def archive_host(checkout, revision, directory):
    directory.mkdir(parents=True)
    with tempfile.TemporaryFile() as archive:
        subprocess.run(
            ["git", "-C", str(checkout), "archive", "--format=tar", revision],
            stdout=archive, check=True,
        )
        archive.seek(0)
        subprocess.run(["tar", "-xf", "-", "-C", str(directory)], stdin=archive, check=True)
    if digest((directory / SOURCE).read_bytes()) != SOURCE_SHA256:
        raise ValueError(f"unexpected file hash for {revision}:{SOURCE}")

    # Charon's root filter cannot select a Rust impl directly.
    with (directory / ENTRY).open("ab") as entry:
        entry.write(b"\n" + WRAPPER)


def check(args):
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_text())
    revision = inventory["host_revision"]
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty output directory: {output}")

    native = output / "source"
    archive_host(args.host, revision, native)
    extraction = output / "proof"
    command = [
        sys.executable, str(ROOT / "scripts/extract.py"),
        "--manifest", str(native / "Cargo.toml"),
        "--output", str(extraction),
        "--name", "NativeBudget",
        "--root", "crate::budget::native_budget_evaluate",
        "--root", "crate::budget::native_budget_scale",
        "--cargo-arg=-p", "--cargo-arg=soroban-env-host", "--cargo-arg=--lib",
        "--cargo-arg=--locked",
        "--bridge", str(ROOT / "examples/native-budget/Bridge.lean"),
        "--opaque", OPAQUE_ERROR,
        "--external-models", str(ROOT / "examples/native-budget/SourceModels"),
        "--check",
    ]
    for theorem in METHODS.values():
        command.extend(("--theorem", theorem))
    for flag in ("charon", "aeneas", "aeneas_library"):
        value = getattr(args, flag)
        if value is not None:
            command.extend((f"--{flag.replace('_', '-')}", str(value.resolve())))
    subprocess.run(command, check=True, env={**os.environ, "GIT_REVISION": revision})

    evidence = json.loads((extraction / "extraction.json").read_text())
    if not set(METHODS.values()) <= set(evidence["checked_theorems"]):
        raise ValueError("extraction did not audit all requested budget theorems")
    if evidence["translated_local_sources_sha256"].get(SOURCE) != SOURCE_SHA256:
        raise ValueError("extraction did not use the pinned native source")

    translation = json.loads((extraction / "translation.json").read_text())
    translated = {
        function["lean_name"] for function in translation["functions"]
        if function.get("is_local") and not function.get("is_opaque")
        and function.get("source", {}).get("file") == SOURCE
    }
    if translation["crate"] != "soroban_env_host" or not set(METHODS) <= translated:
        raise ValueError("the original native budget methods were not translated")
    external_functions = {
        function["rust_name"] for function in translation["functions"] if function["is_opaque"]
    }
    if external_functions != {EXTERNAL_MULTIPLY}:
        raise ValueError(f"unexpected external Rust functions: {external_functions}")
    if evidence["opaque_items"] != [OPAQUE_ERROR] or set(evidence["external_models_sha256"]) != {
        "NativeBudget/Code/FunsExternal.lean", "NativeBudget/Code/TypesExternal.lean"
    }:
        raise ValueError("the extraction dependencies differ from the budget proof boundary")

    report = {
        "scope": "pinned-rust-native-method-model",
        "protocol": inventory["protocol"],
        "host_revision": revision,
        "upstream_source": SOURCE,
        "upstream_source_sha256": SOURCE_SHA256,
        "extraction_entry": ENTRY,
        "extraction_entry_sha256": digest((native / ENTRY).read_bytes()),
        "checked_theorems": list(METHODS.values()),
        "translated_methods": list(METHODS),
        "external_functions": sorted(external_functions),
        "opaque_types": [OPAQUE_ERROR],
        "external_models_sha256": evidence["external_models_sha256"],
        "extraction_report": "proof/extraction.json",
    }
    report_path = output / "native-budget.json"
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    print(report_path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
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
