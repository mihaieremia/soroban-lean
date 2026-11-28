#!/usr/bin/env python3
"""Extract the pinned host settlement method and link the native Wasmi reader and reset."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from test_native_wasmi_integer import digest


ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / "examples/native-fuel-settlement"
SOURCE = "soroban-env-host/src/vm/fuel_refillable.rs"
SOURCE_SHA256 = "b8e65b7971534028a2e4f2e865653cee23252a4b750ba5c9da35071b7b1cb110"
METHOD = "NativeFuelSettlement.Code.vm.fuel_refillable.FuelRefillable.return_fuel_to_host.default"
RUST_METHOD = "soroban_env_host::vm::fuel_refillable::FuelRefillable::return_fuel_to_host"
OPAQUE_MODULES = ["crate::host", "crate::budget"]
EXTERNAL_FUNCTIONS = {
    "soroban_env_host::budget::{impl soroban_env_host::budget::AsBudget for soroban_env_host::host::Host}::as_budget",
    "soroban_env_host::budget::{soroban_env_host::budget::Budget}::bulk_charge",
    "soroban_env_host::budget::{soroban_env_host::budget::Budget}::get_wasmi_fuel_remaining",
    "soroban_env_host::host::error::{soroban_env_host::host::Host}::err",
}
EXTERNAL_TYPES = {
    "soroban_env_common::val::Val",
    "soroban_env_host::budget::Budget",
    "soroban_env_host::host::Host",
    "soroban_env_host::host::error::HostError",
}
THEOREMS = [
    f"NativeFuelSettlement.Bridge.{name}" for name in (
        "return_fuel_matches", "consumed_error_keeps_store",
        "charge_error_keeps_store", "successful_charge_resets_store",
    )
]
LINKED_THEOREMS = [
    "NativeFuelSettlement.Linked.disabled_metering_keeps_store",
    "NativeFuelSettlement.Linked.settlement_matches_store_effects",
    "NativeFuelSettlement.Linked.settlement_matches_meter_model",
]
WRAPPER = b"""

#[allow(dead_code)]
pub(crate) fn native_fuel_settlement<R: FuelRefillable>(
    store: &mut R,
    host: &Host,
) -> Result<(), HostError> {
    store.return_fuel_to_host(host)
}
"""


def archive_host(host, revision, source):
    source.mkdir(parents=True)
    with tempfile.TemporaryFile() as archive:
        subprocess.run(
            ["git", "-C", str(host), "archive", "--format=tar", revision],
            stdout=archive, check=True,
        )
        archive.seek(0)
        subprocess.run(["tar", "-xf", "-", "-C", str(source)], stdin=archive, check=True)
    entry = source / SOURCE
    original = entry.read_bytes()
    if digest(original) != SOURCE_SHA256:
        raise ValueError("the pinned settlement source hash did not match")
    entry.write_bytes(original + WRAPPER)
    return digest(entry.read_bytes())


def qualify_host_namespace(extraction):
    """Disambiguate Aeneas namespace references from the generated host binder."""
    code = extraction / "NativeFuelSettlement/Code/Funs.lean"
    original = code.read_bytes()
    qualified, count = re.subn(
        rb"(?<![\w.])host\.(?=(?:Host|error)\.)",
        b"_root_.NativeFuelSettlement.Code.host.",
        original,
    )
    if count == 0:
        raise ValueError("the expected Aeneas namespace collision was absent")
    code.with_name("Funs.original.lean.txt").write_bytes(original)
    code.write_bytes(qualified)
    return {
        "namespace_references_qualified": count,
        "original_sha256": digest(original),
        "compiled_sha256": digest(qualified),
    }


def check(args):
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_text())
    revision = inventory["host_revision"]
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty output directory: {output}")

    source = output / "source"
    entry_hash = archive_host(args.host, revision, source)
    tools = [
        argument
        for option in ("charon", "aeneas", "aeneas_library")
        if (value := getattr(args, option)) is not None
        for argument in (f"--{option.replace('_', '-')}", str(value.resolve()))
    ]

    extraction = output / "proof"
    command = [
        sys.executable, str(ROOT / "scripts/extract.py"),
        "--manifest", str(source / "Cargo.toml"), "--output", str(extraction),
        "--name", "NativeFuelSettlement", "--bridge", str(EXAMPLE / "Bridge.lean"),
        "--external-models", str(EXAMPLE / "SourceModels"),
        "--root", "crate::vm::fuel_refillable::native_fuel_settlement",
        "--cargo-arg=-p", "--cargo-arg=soroban-env-host", "--cargo-arg=--lib",
        "--cargo-arg=--locked", *tools,
    ]
    for item in OPAQUE_MODULES:
        command.extend(("--opaque", item))
    subprocess.run(command, check=True, env={**os.environ, "GIT_REVISION": revision})

    evidence = json.loads((extraction / "extraction.json").read_text())
    translation = json.loads((extraction / "translation.json").read_text())
    methods = [
        item for item in translation["functions"]
        if item["lean_name"] == METHOD and item["rust_name"] == RUST_METHOD
        and item["is_local"] and not item["is_opaque"] and item["source"]["file"] == SOURCE
    ]
    if translation["crate"] != "soroban_env_host" or len(methods) != 1:
        raise ValueError("the original Rust settlement body was not translated")
    if evidence["translated_local_sources_sha256"].get(SOURCE) != entry_hash:
        raise ValueError("the translation did not use the pinned settlement source")
    external_functions = {
        item["rust_name"] for item in translation["functions"] if item["is_opaque"]
    }
    external_types = {
        item["rust_name"] for item in translation["types"]
        if item["lean_file"] == "NativeFuelSettlement/Code/TypesExternal_Template.lean"
    }
    if (external_functions != EXTERNAL_FUNCTIONS or external_types != EXTERNAL_TYPES
        or evidence["opaque_items"] != OPAQUE_MODULES
        or evidence["missing_external_models"]
    ):
        raise ValueError("the settlement translation dependencies differ from the proof boundary")
    qualification = qualify_host_namespace(extraction)
    with (extraction / "NativeFuelSettlement.lean").open("a") as audit:
        for theorem in THEOREMS:
            audit.write(f"#audit_soroban_theorem {theorem}\n")
    subprocess.run(["lake", "build"], cwd=extraction, check=True)

    wasmi = output / "wasmi"
    subprocess.run([
        sys.executable, str(ROOT / "scripts/test_native_wasmi_fuel.py"),
        "--host", str(args.host.resolve()), "--crate", str(args.crate.resolve()),
        "--output", str(wasmi), *tools,
    ], check=True)
    linked = EXAMPLE / "Linked.lean"
    wasmi_library = wasmi / "proof/.lake/build/lib/lean"
    lean_path = os.pathsep.join(filter(None, (str(wasmi_library), os.environ.get("LEAN_PATH"))))
    subprocess.run(
        ["lake", "env", "lean", str(linked)],
        cwd=extraction, env={**os.environ, "LEAN_PATH": lean_path}, check=True,
    )

    report = {
        "scope": "pinned-host-fuel-settlement-with-modeled-budget-charge",
        "protocol": inventory["protocol"],
        "host_revision": revision,
        "upstream_source": SOURCE,
        "upstream_source_sha256": SOURCE_SHA256,
        "extraction_entry_sha256": entry_hash,
        "translated_method": methods[0],
        "external_functions": sorted(external_functions),
        "external_types": sorted(external_types),
        "external_models_sha256": evidence["external_models_sha256"],
        "generated_lean_qualification": qualification,
        "checked_theorems": [*THEOREMS, *LINKED_THEOREMS],
        "linked_proof_sha256": digest(linked.read_bytes()),
        "wasmi_report": "wasmi/native-wasmi-fuel.json",
        "extraction_report": "proof/extraction.json",
    }
    path = output / "native-fuel-settlement.json"
    path.write_text(json.dumps(report, indent=2) + "\n")
    print(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--host", type=Path, required=True, help="checkout with the pinned host commit")
    parser.add_argument("--crate", type=Path, required=True, help="original Soroban Wasmi crate archive")
    parser.add_argument("--output", type=Path, required=True, help="empty evidence directory")
    parser.add_argument("--charon", type=Path)
    parser.add_argument("--aeneas", type=Path)
    parser.add_argument("--aeneas-library", type=Path)
    args = parser.parse_args()
    try:
        check(args)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native fuel settlement extraction failed: {error}\n")


if __name__ == "__main__":
    main()
