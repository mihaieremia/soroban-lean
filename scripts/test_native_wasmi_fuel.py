#!/usr/bin/env python3
"""Extract the pinned Soroban Wasmi fuel counters and link the production budget proof."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tomllib

from test_native_wasmi_integer import digest


ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / "examples/native-wasmi-fuel"
PACKAGE = "soroban-wasmi"
ARCHIVE_SHA256 = "3c596eadd9cbbbef8a33972972bd3c482de5ad44f42a3e8f2c69be21ec8e6d00"
STORE_SOURCE = "src/store.rs"
ENTRY = "src/lib.rs"
SOURCE_HASHES = {
    STORE_SOURCE: "b9016f901590b02d276b99e6c8de3f49ccc5c35b8b151e8c761bac3d673a8051",
    ENTRY: "7b2612ddc5d4ef46152eae3d3f3bef89361d0c6a36bfe81cec53dd4d1134d749",
}
EXTERNAL = "core::option::{core::option::Option<T>}::unwrap_or_else"
METHODS = {
    f"NativeWasmiFuel.Code.store.Fuel.{name}": f"NativeWasmiFuel.Bridge.{name}_matches"
    for name in ("fuel_consumed", "add_fuel", "reset_fuel")
}
THEOREMS = [*METHODS.values(), "NativeWasmiFuel.Bridge.refill_clean_counter"]
LINKED_THEOREM = "NativeWasmiFuel.Linked.refill_from_pinned_budget"
WRAPPERS = """
pub mod native_fuel_proof {
    use crate::store::Fuel;

    pub fn reset_counter(counter: &mut Fuel) { counter.reset_fuel(); }
    pub fn consumed_counter(counter: &Fuel) -> u64 { counter.fuel_consumed() }
    pub fn add_counter(counter: &mut Fuel, delta: u64) { counter.add_fuel(delta); }
}
"""


def verify_archive(args, inventory):
    revision = inventory["host_revision"]
    lock = subprocess.check_output(["git", "-C", str(args.host), "show", f"{revision}:Cargo.lock"])
    packages = tomllib.loads(lock.decode())["package"]
    engines = [item for item in packages if item["name"] == PACKAGE]
    if len(engines) != 1 or (engines[0]["version"], engines[0].get("checksum")) != (
        inventory["wasmi"], ARCHIVE_SHA256
    ):
        raise ValueError("pinned host lockfile does not match the expected Wasmi dependency")
    if digest(args.crate.read_bytes()) != ARCHIVE_SHA256:
        raise ValueError("crate archive does not match the host lockfile")
    return digest(lock)


def check(args):
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_text())
    lock_hash = verify_archive(args, inventory)
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty output directory: {output}")

    source_root = output / "source"
    source_root.mkdir(parents=True)
    subprocess.run(["tar", "-xf", str(args.crate.resolve()), "-C", str(source_root)], check=True)
    source = source_root / f"{PACKAGE}-{inventory['wasmi']}"
    for path, expected in SOURCE_HASHES.items():
        if digest((source / path).read_bytes()) != expected:
            raise ValueError(f"unexpected Wasmi source hash: {path}")
    # Charon roots call the original Rust methods through a concrete receiver.
    with (source / ENTRY).open("a") as entry:
        entry.write(WRAPPERS)

    tools = [
        argument
        for option in ("charon", "aeneas", "aeneas_library")
        if (value := getattr(args, option)) is not None
        for argument in (f"--{option.replace('_', '-')}", str(value.resolve()))
    ]
    budget = output / "budget"
    subprocess.run([
        sys.executable, str(ROOT / "scripts/test_native_budget.py"),
        "--host", str(args.host.resolve()), "--output", str(budget), *tools,
    ], check=True)

    extraction = output / "proof"
    command = [
        sys.executable, str(ROOT / "scripts/extract.py"),
        "--manifest", str(source / "Cargo.toml"), "--output", str(extraction),
        "--name", "NativeWasmiFuel", "--bridge", str(EXAMPLE / "Bridge.lean"),
        "--external-models", str(EXAMPLE), "--cargo-arg=--lib", "--check",
        *tools,
    ]
    for root in ("reset_counter", "consumed_counter", "add_counter"):
        command.extend(("--root", f"crate::native_fuel_proof::{root}"))
    for theorem in THEOREMS:
        command.extend(("--theorem", theorem))
    subprocess.run(command, check=True)

    evidence = json.loads((extraction / "extraction.json").read_text())
    translation = json.loads((extraction / "translation.json").read_text())
    native_methods = {
        item["lean_name"] for item in translation["functions"]
        if item["is_local"] and not item["is_opaque"] and item["source"]["file"] == STORE_SOURCE
    }
    external = {item["rust_name"] for item in translation["functions"] if item["is_opaque"]}
    if translation["crate"] != "soroban_wasmi" or not METHODS.keys() <= native_methods:
        raise ValueError("the production Wasmi counter methods were not translated")
    if evidence["translated_local_sources_sha256"].get(STORE_SOURCE) != SOURCE_HASHES[STORE_SOURCE]:
        raise ValueError("the Wasmi extraction did not use the pinned source")
    if set(evidence["checked_theorems"]) != set(THEOREMS):
        raise ValueError("the Wasmi extraction did not audit all counter theorems")
    if external != {EXTERNAL} or evidence["opaque_items"] or set(evidence["external_models_sha256"]) != {
        "NativeWasmiFuel/Code/FunsExternal.lean"
    }:
        raise ValueError("unexpected Wasmi extraction dependencies")

    linked = EXAMPLE / "Linked.lean"
    budget_library = budget / "proof/.lake/build/lib/lean"
    lean_path = os.pathsep.join(filter(None, (str(budget_library), os.environ.get("LEAN_PATH"))))
    subprocess.run(
        ["lake", "env", "lean", str(linked)],
        cwd=extraction, env={**os.environ, "LEAN_PATH": lean_path}, check=True,
    )
    report = {
        "scope": "pinned-host-budget-and-wasmi-fuel-counters",
        "protocol": inventory["protocol"],
        "host_revision": inventory["host_revision"],
        "host_lock_sha256": lock_hash,
        "wasmi_version": inventory["wasmi"],
        "wasmi_archive_sha256": ARCHIVE_SHA256,
        "upstream_wasmi_sources_sha256": SOURCE_HASHES,
        "translated_methods": list(METHODS),
        "external_functions": sorted(external),
        "external_models_sha256": evidence["external_models_sha256"],
        "checked_theorems": [*THEOREMS, LINKED_THEOREM],
        "linked_proof_sha256": digest(linked.read_bytes()),
        "budget_report": "budget/native-budget.json",
        "extraction_report": "proof/extraction.json",
    }
    path = output / "native-wasmi-fuel.json"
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
        parser.exit(1, f"native Wasmi fuel extraction failed: {error}\n")


if __name__ == "__main__":
    main()
