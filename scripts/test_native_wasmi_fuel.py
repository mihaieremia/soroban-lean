#!/usr/bin/env python3
"""Verify the pinned Wasmi fuel store and its link to the Soroban budget."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

from test_native_wasmi_integer import digest


ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / "examples/native-wasmi-fuel"
PACKAGE = "soroban-wasmi"
ARCHIVE_SHA256 = "3c596eadd9cbbbef8a33972972bd3c482de5ad44f42a3e8f2c69be21ec8e6d00"
STORE_SOURCE = "src/store.rs"
CALLER_SOURCE = "src/func/caller.rs"
ENTRY = "src/lib.rs"
SOURCE_HASHES = {
    STORE_SOURCE: "b9016f901590b02d276b99e6c8de3f49ccc5c35b8b151e8c761bac3d673a8051",
    CALLER_SOURCE: "e3b2cbbd9f83ce2436752f50e6a56254bce832c2e7fc5c6b19fa8cda0e0889f5",
    ENTRY: "7b2612ddc5d4ef46152eae3d3f3bef89361d0c6a36bfe81cec53dd4d1134d749",
    "src/engine/mod.rs": "22156714c5fba9a7e41f0991e0ab5b832c930c31e05c8e5b325fbcd1bdf828fe",
    "src/engine/config.rs": "eb16cecefa228044764d5c7a2506194d5ee9db02f3a1688aa1ea282f9ed6e9fd",
}
EXTERNAL_FUNCTIONS = {
    "core::result::{core::result::Result<T, E>}::ok",
    "core::option::{impl core::ops::try_trait::Try for core::option::Option<T>}::branch",
    "core::option::{impl core::ops::try_trait::FromResidual<core::option::Option<!>> for core::option::Option<T>}::from_residual",
    "core::option::{core::option::Option<T>}::unwrap_or_else",
    "alloc::sync::{impl core::ops::deref::Deref<T> for alloc::sync::Arc<T>}::deref",
}
OPAQUE_TYPES = [
    "crate::func::TrampolineEntity",
    "crate::store::ResourceLimiterQuery",
    "crate::externref::ExternObjectEntity",
    "crate::module::init_expr::ExprOp",
]
EXTERNAL_TYPES = {
    *("soroban_wasmi::" + typ.removeprefix("crate::") for typ in OPAQUE_TYPES),
    "core::num::niche_types::NonZeroU32Inner",
    "core::num::nonzero::NonZero",
    "alloc::collections::btree::map::BTreeMap",
    "alloc::sync::Arc",
    "spin::mutex::Mutex",
    "spin::rwlock::RwLock",
    "wasmi_arena::dedup::DedupArena",
    "wasmi_arena::guarded::GuardedEntity",
    "wasmi_arena::Arena",
    "wasmi_core::units::Pages",
    "wasmi_core::untyped::UntypedValue",
}
METHODS = {
    **{
        f"NativeWasmiFuel.Code.store.Fuel.{name}": f"NativeWasmiFuel.Bridge.{name}_matches"
        for name in ("fuel_consumed", "add_fuel", "reset_fuel", "consume_fuel")
    },
    **{
        f"NativeWasmiFuel.Code.store.Store.{name}": f"NativeWasmiFuel.Bridge.store_{name}_matches"
        for name in ("add_fuel", "reset_fuel", "fuel_consumed", "fuel_total")
    },
    **{
        f"NativeWasmiFuel.Code.func.caller.Caller.{name}": f"NativeWasmiFuel.Bridge.caller_{name}_matches"
        for name in ("add_fuel", "reset_fuel", "fuel_consumed", "fuel_total")
    },
}
THEOREMS = [*METHODS.values(), "NativeWasmiFuel.Bridge.add_fuel_clean_counter",
            "NativeWasmiFuel.Bridge.refill_clean_counter", "NativeWasmiFuel.Bridge.consume_fuel_projects"]
LINKED_THEOREMS = [
    "NativeWasmiFuel.Linked.refill_from_pinned_budget",
    "NativeWasmiFuel.Linked.refill_store_from_pinned_budget",
    "NativeWasmiFuel.Linked.charge_refilled_counter",
]
WRAPPERS = """
pub mod native_fuel_proof {
    use crate::{core::TrapCode, errors::FuelError, store::Fuel, Caller, Store};

    pub fn reset_counter(counter: &mut Fuel) { counter.reset_fuel(); }
    pub fn consumed_counter(counter: &Fuel) -> u64 { counter.fuel_consumed() }
    pub fn add_counter(counter: &mut Fuel, delta: u64) { counter.add_fuel(delta); }
    pub fn consume_counter(counter: &mut Fuel, delta: u64) -> Result<u64, TrapCode> {
        counter.consume_fuel(delta)
    }
    pub fn consumed_store(state: &Store<()>) -> Option<u64> { state.fuel_consumed() }
    pub fn total_store(state: &Store<()>) -> Option<u64> { state.fuel_total() }
    pub fn reset_store(state: &mut Store<()>) -> Result<(), FuelError> { state.reset_fuel() }
    pub fn add_store(state: &mut Store<()>, delta: u64) -> Result<(), FuelError> {
        state.add_fuel(delta)
    }
    pub fn consumed_caller(state: &Caller<'_, ()>) -> Option<u64> { state.fuel_consumed() }
    pub fn total_caller(state: &Caller<'_, ()>) -> Option<u64> { state.fuel_total() }
    pub fn add_caller(state: &mut Caller<'_, ()>, delta: u64) -> Result<(), FuelError> {
        state.add_fuel(delta)
    }
    pub fn reset_caller(state: &mut Caller<'_, ()>) -> Result<(), FuelError> {
        state.reset_fuel()
    }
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
    return lock


HOST_FUEL_CONFIG = "soroban-env-host/src/budget/wasmi_helper.rs"
HOST_FUEL_CONFIG_SHA256 = "72c4869ce8a190b7afb82091692330700c6f43ba984164815d95ca3c1d62b6b3"
X2_FIXTURE_SHA256 = "c87031f3c59f06c8d4f48383e2e29393502961eae4d45e424727ac7c5d3a3446"


def verify_fixture_prefix(host, crate_archive, wasm_bytes, inventory, lock, output):
    if digest(wasm_bytes) != X2_FIXTURE_SHA256:
        raise ValueError("expected the exact ledger-version fixture from the native linker audit")
    config = subprocess.check_output([
        "git", "-C", str(host), "show", f"{inventory['host_revision']}:{HOST_FUEL_CONFIG}",
    ])
    if digest(config) != HOST_FUEL_CONFIG_SHA256:
        raise ValueError("the pinned Soroban fuel calibration changed")
    config = config.decode()
    costs = re.search(r"(?ms)^pub\(crate\) fn load_calibrated_fuel_costs\(\) -> FuelCosts \{.*?^\}", config)
    setup = re.search(r"(?ms)^    config\n        \.consume_fuel\(true\).*?\.set_fuel_costs\(fuel_costs\);", config)
    if costs is None or setup is None:
        raise ValueError("could not isolate the pinned configuration and calibrated costs")

    root = output / "compiled-prefix"
    root.mkdir(parents=True)
    wasm = root / "fixture.wasm"
    wasm.write_bytes(wasm_bytes)
    subprocess.run(["tar", "-xf", str(crate_archive.resolve()), "-C", str(root)], check=True)
    crate = f"{PACKAGE}-{inventory['wasmi']}"
    source = root / crate
    sources = {}
    for filename, functions in {
        "src/engine/mod.rs": ("pub(crate) fn resolve_instr(", "fn resolve_instr("),
        "src/engine/code_map.rs": ("pub fn get_instr(", "pub fn instr_end("),
    }.items():
        file = source / filename
        original = file.read_bytes()
        sources[filename] = digest(original)
        patched = original.decode()
        for function in functions:
            marker = f"    #[cfg(test)]\n    {function}"
            if patched.count(marker) != 1:
                raise ValueError(f"cannot enable Wasmi's instruction reader: {function}")
            patched = patched.replace(marker, f"    {function}", 1)
        file.write_text(patched)
    probe = (EXAMPLE / "BlockProbe.rs").read_bytes()
    with (source / "src/engine/mod.rs").open("ab") as engine:
        engine.write(b"\n" + probe)
    with (source / ENTRY).open("a") as entry:
        entry.write("\npub use engine::soroban_x2_compiled_prefix;\n")

    runtime = root / "runner"
    (runtime / "src").mkdir(parents=True)
    (runtime / "Cargo.toml").write_text(
        '[package]\nname = "soroban_x2_compiled_prefix"\nversion = "0.0.0"\nedition = "2021"\n'
        f'[dependencies]\nsoroban-wasmi = {{ path = "../{crate}" }}\n'
    )
    (runtime / "src/main.rs").write_text(
        "use soroban_wasmi::{Config, FuelCosts, FuelConsumptionMode, soroban_x2_compiled_prefix};\n"
        f"{costs[0]}\n\n"
        "fn main() {\n"
        "    let input = std::env::args_os().nth(1).expect(\"fixture path\");\n"
        "    let wasm = std::fs::read(input).expect(\"fixture bytes\");\n"
        "    let mut config = Config::default();\n"
        "    let fuel_costs = load_calibrated_fuel_costs();\n"
        f"{setup[0]}\n"
        "    let (amount, target, drop, keep) = soroban_x2_compiled_prefix(&wasm, &config);\n"
        '    println!("{amount} {target} {drop} {keep}");\n'
        "}\n"
    )
    (runtime / "Cargo.lock").write_bytes(lock)
    with (root / "runtime.log").open("w") as log:
        subprocess.run(["cargo", "build"], cwd=runtime, stdout=log, stderr=subprocess.STDOUT, check=True)
        observed = subprocess.check_output(
            ["cargo", "run", "--locked", "--quiet", "--", str(wasm)],
            cwd=runtime, stderr=log, text=True,
        ).strip()
    runtime_lock = (runtime / "Cargo.lock").read_bytes()

    def resolved_packages(data):
        return {(item["name"], item["version"], item.get("source"), item.get("checksum"))
                for item in tomllib.loads(data.decode())["package"]
                if item["name"] not in (PACKAGE, "soroban_x2_compiled_prefix")}

    if not resolved_packages(runtime_lock) <= resolved_packages(lock):
        raise ValueError("the compiled prefix resolved dependencies outside the pinned host lock")
    if observed != "69 0 0 1":
        raise ValueError(f"unexpected Wasmi ledger-version fixture lowering: {observed}")
    return {
        "artifact_sha256": X2_FIXTURE_SHA256,
        "host_fuel_config_sha256": HOST_FUEL_CONFIG_SHA256,
        "wasmi_instruction_reader_sources_sha256": sources,
        "probe_sha256": digest(probe),
        "probe_lock_sha256": digest(runtime_lock),
        "observed_instructions": [["ConsumeFuel", 69], ["Call", 0], ["Return", 0, 1]],
    }


def check(args):
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_text())
    lock = verify_archive(args, inventory)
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
    (source / "Cargo.lock").write_bytes(lock)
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
        "--external-models", str(EXAMPLE), "--cargo-arg=--lib", "--scope-lean-discriminants", "--check",
        *tools,
    ]
    for root in ("reset_counter", "consumed_counter", "add_counter", "consume_counter", "reset_store", "add_store",
                 "consumed_store", "total_store", "consumed_caller", "total_caller", "add_caller",
                 "reset_caller"):
        command.extend(("--root", f"crate::native_fuel_proof::{root}"))
    for boundary in OPAQUE_TYPES:
        command.extend(("--opaque", boundary))
    for theorem in THEOREMS:
        command.extend(("--theorem", theorem))
    subprocess.run(command, check=True)

    evidence = json.loads((extraction / "extraction.json").read_text())
    translation = json.loads((extraction / "translation.json").read_text())
    native_methods = {
        item["lean_name"] for item in translation["functions"]
        if item["is_local"] and not item["is_opaque"]
        and item["source"]["file"] in (STORE_SOURCE, CALLER_SOURCE)
    }
    external_functions = {
        item["rust_name"] for item in translation["functions"] if item["is_opaque"]
    }
    external_types = {
        item["rust_name"] for item in translation["types"]
        if item["lean_file"] == "NativeWasmiFuel/Code/TypesExternal_Template.lean"
    }
    if translation["crate"] != "soroban_wasmi" or not METHODS.keys() <= native_methods:
        raise ValueError("the production Wasmi fuel methods were not translated")
    for source_path, expected in SOURCE_HASHES.items():
        if source_path == ENTRY:
            expected = digest((source / ENTRY).read_bytes())
        if evidence["translated_local_sources_sha256"].get(source_path) != expected:
            raise ValueError(f"the Wasmi extraction did not use the pinned source: {source_path}")
    if set(evidence["checked_theorems"]) != set(THEOREMS):
        raise ValueError("the Wasmi extraction did not audit all counter theorems")
    if (external_functions != EXTERNAL_FUNCTIONS or external_types != EXTERNAL_TYPES
        or evidence["opaque_items"] != OPAQUE_TYPES
        or set(evidence["external_models_sha256"]) != {
            "NativeWasmiFuel/Code/FunsExternal.lean", "NativeWasmiFuel/Code/TypesExternal.lean",
        }
    ):
        raise ValueError("unexpected Wasmi extraction dependencies")

    linked = EXAMPLE / "Linked.lean"
    budget_library = budget / "proof/.lake/build/lib/lean"
    lean_path = os.pathsep.join(filter(None, (str(budget_library), os.environ.get("LEAN_PATH"))))
    subprocess.run(
        ["lake", "env", "lean", str(linked)],
        cwd=extraction, env={**os.environ, "LEAN_PATH": lean_path}, check=True,
    )
    report = {
        "scope": "pinned-host-budget-and-wasmi-fuel-store",
        "protocol": inventory["protocol"],
        "host_revision": inventory["host_revision"],
        "host_lock_sha256": digest(lock),
        "wasmi_extraction_lock_sha256": evidence["cargo_lock_sha256"],
        "wasmi_version": inventory["wasmi"],
        "wasmi_archive_sha256": ARCHIVE_SHA256,
        "upstream_wasmi_sources_sha256": SOURCE_HASHES,
        "translated_methods": list(METHODS),
        "external_functions": sorted(external_functions),
        "external_types": sorted(external_types),
        "external_models_sha256": evidence["external_models_sha256"],
        "checked_theorems": [*THEOREMS, *LINKED_THEOREMS],
        "linked_proof_sha256": digest(linked.read_bytes()),
        "budget_report": "budget/native-budget.json",
        "extraction_report": "proof/extraction.json",
    }
    if args.x2_wasm is not None:
        report["ledger_version_prefix"] = verify_fixture_prefix(
            args.host, args.crate, args.x2_wasm.read_bytes(), inventory, lock, output,
        )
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
    parser.add_argument("--x2-wasm", type=Path, help="exact validated ledger-version artifact from the native linker audit")
    args = parser.parse_args()
    try:
        check(args)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native Wasmi fuel extraction failed: {error}\n")


if __name__ == "__main__":
    main()
