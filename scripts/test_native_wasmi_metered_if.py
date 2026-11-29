#!/usr/bin/env python3
"""Check the pinned Wasmi fuel gates and conditional branch for a final if/else."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

from test_native_wasmi_dispatch import read_source, require
from test_native_wasmi_integer import ENGINE_SHA256, EXAMPLE, ROOT, digest, verify_lock
from test_native_wasmi_metered_integer import audited_inputs, audit_sources as audit_root


SOURCE = EXAMPLE / "MeteredIf.lean"
PROBE = EXAMPLE / "MeteredIfProbe.rs"
WAT = EXAMPLE / "MeteredIfSamples.wat"
THEOREMS = [f"NativeWasmi.MeteredIf.{name}" for name in (
    "lower_charges", "branch_selects_prefix", "conditional_addresses", "closing_branch_address",
    "invoke_projects", "arm_matches_vm", "admitted_matches_vm",
)]
TRANSLATOR = "src/engine/func_builder/translator.rs"
EXECUTOR = "src/engine/executor.rs"
RUNNER = """use soroban_wasmi::{native_integer_if_prefixes, Config, Engine, FuelCosts, FuelConsumptionMode, Linker, Module, Store};
use soroban_wasmi::core::TrapCode;

fn main() {
    let wasm = include_bytes!("../samples.wasm");
    for base in [1, 7] {
        let config = native_config(base);
        let compiled = native_integer_if_prefixes(wasm, &config);
        let expected = [5 * base as i64, 4 * base as i64, 2 * base as i64, 6, 3, 0, 1];
        assert_eq!(compiled, vec![expected, expected]);
        println!("prefix {base} {compiled:?}");
        let engine = Engine::new(&config);
        let module = Module::new(&engine, &wasm[..]).unwrap();
        let linker = Linker::new(&engine);
        for (name, arm, expected) in [("then_arm", 4, 42), ("else_arm", 2, 2)] {
            let root = 5 * base;
            let total = root + arm * base;
            for supplied in [root - 1, root, total - 1, total, total + 1] {
                let mut store = Store::new(&engine, ());
                store.add_fuel(supplied).unwrap();
                let instance = linker.instantiate(&mut store, &module).unwrap()
                    .ensure_no_start(&mut store).unwrap();
                let result = instance.get_typed_func::<(), i64>(&store, name).unwrap().call(&mut store, ());
                let spent = store.fuel_consumed().unwrap();
                if supplied >= total {
                    assert_eq!(result.unwrap(), expected);
                    assert_eq!(spent, total);
                    println!("run {name} {base} {supplied} {spent} {expected}");
                } else {
                    assert!(matches!(result.unwrap_err().trap_code(), Some(TrapCode::OutOfFuel)));
                    assert_eq!(spent, if supplied < root { 0 } else { root });
                    println!("run {name} {base} {supplied} {spent} out_of_fuel");
                }
            }
        }
    }
}
"""


def audited_metered(args, inventory, lock):
    path = args.metered / "native-wasmi-metered-integer.json"
    data = json.loads(path.read_bytes())
    input_reports = audited_inputs(args, inventory, lock)
    if (data["host_revision"] != inventory["host_revision"] or
        data["host_lock_sha256"] != digest(lock) or data["engine_archive_sha256"] != ENGINE_SHA256 or
        data["input_reports_sha256"] != input_reports or
        data["model_sha256"] != digest((EXAMPLE / "Metered.lean").read_bytes()) or
        "NativeWasmi.Metered.compiled_matches_vm" not in data["checked_theorems"]):
        raise ValueError("expected the checked pinned metered integer model")
    persisted = args.metered / "proof/NativeWasmi/Metered.lean"
    if digest(persisted.read_bytes()) != data["model_sha256"]:
        raise ValueError("the imported metered integer model changed")
    dispatch = json.loads((args.dispatch / "native-wasmi-dispatch.json").read_bytes())
    required = {"NativeWasmi.Branch.offset_destination", "NativeWasmi.Branch.word32_zero"}
    if not required <= set(dispatch["checked_theorems"]):
        raise ValueError("expected the audited signed branch offset and i32 condition checks")
    for path in (EXAMPLE / "Branch.lean", args.dispatch / "proof/NativeWasmi/Branch.lean"):
        if digest(path.read_bytes()) != dispatch["branch_model_sha256"]:
            raise ValueError(f"the audited branch model changed: {path}")
    lock_path = args.metered / "native-probe/runner/Cargo.lock"
    if digest(lock_path.read_bytes()) != data["native_probe"]["lock_sha256"]:
        raise ValueError("the audited metered runner's lockfile changed")
    return path, lock_path


def audit_sources(args, inventory):
    hashes, root_excerpts, config = audit_root(args, inventory)
    package = f"soroban-wasmi-{inventory['wasmi']}"
    engine = {path: read_source(args.engine, package, path, ENGINE_SHA256)[0]
              for path in (TRANSLATOR, EXECUTOR)}
    excerpts = []

    def at(path, *fragments):
        for fragment in fragments:
            require(engine[path], path, fragment, excerpts)

    at(TRANSLATOR, """
        self.stack_height.pop1();
        let stack_height = self.frame_stack_height(block_type);
        let else_label = self.alloc.inst_builder.new_label();
        let end_label = self.alloc.inst_builder.new_label();
        self.bump_fuel_consumption(self.fuel_costs().base)?;
        let branch_offset = self.branch_offset(else_label)?;
        self.alloc.inst_builder.push_inst(Instruction::BrIfEqz(branch_offset));
        let consume_fuel = self.is_fuel_metering_enabled().then(|| {
            self.alloc.inst_builder.push_inst(self.make_consume_fuel_base())
        });
        self.alloc.control_frames.push_frame(IfControlFrame::new(
            block_type, end_label, else_label, stack_height, consume_fuel,
        ));
    """, """
        fn visit_else(&mut self) -> Result<(), TranslationError> {
            let mut if_frame = match self.alloc.control_frames.pop_frame() {
    """, """
        if_frame.update_end_of_then_reachability(reachable);
        if reachable {
            self.bump_fuel_consumption(self.fuel_costs().base)?;
            let offset = self.branch_offset(if_frame.end_label())?;
            self.alloc.inst_builder.push_inst(Instruction::Br(offset));
        }
        self.alloc.inst_builder.pin_label(if_frame.else_label());
        self.is_fuel_metering_enabled().then(|| {
            let consume_fuel = self.alloc.inst_builder.push_inst(self.make_consume_fuel_base());
            if_frame.update_consume_fuel_instr(consume_fuel);
        });
    """,
       "self.alloc.inst_builder.pin_label(frame.end_label());",
       "self.alloc.control_frames.push_frame(if_frame); self.reachable = true;")
    at(EXECUTOR, "Instr::BrIfEqz(offset) => self.visit_br_if_eqz(offset),",
       "Instr::Br(offset) => self.visit_br(offset),",
       """
        fn visit_br_if_eqz(&mut self, offset: BranchOffset) {
            let condition = self.sp.pop_as();
            if condition { self.next_instr() } else { self.branch_to(offset) }
        }
       """,
       "fn visit_br(&mut self, offset: BranchOffset) { self.branch_to(offset) }")
    return hashes, root_excerpts + excerpts, config


def native_probe(args, inventory, lock_path, config, output):
    root = output / "native-probe"
    root.mkdir()
    wasm = root / "samples.wasm"
    subprocess.run(["wat2wasm", str(WAT), "-o", str(wasm)], check=True)
    package = f"soroban-wasmi-{inventory['wasmi']}"
    subprocess.run(["tar", "-xf", str(args.engine), "-C", str(root)], check=True)
    engine = root / package
    reader_hashes = {}
    for relative, functions in {
        "src/engine/mod.rs": ("pub(crate) fn resolve_instr(", "fn resolve_instr("),
        "src/engine/code_map.rs": ("pub fn get_instr(", "pub fn instr_end("),
    }.items():
        path = engine / relative
        reader_hashes[relative] = digest(path.read_bytes())
        source = path.read_text()
        for function in functions:
            guard = f"    #[cfg(test)]\n    {function}"
            if source.count(guard) != 1:
                raise ValueError(f"pinned instruction reader changed: {function}")
            source = source.replace(guard, f"    {function}", 1)
        path.write_text(source)
    with (engine / "src/engine/mod.rs").open("a") as stream:
        stream.write("\n" + PROBE.read_text())
    with (engine / "src/lib.rs").open("a") as stream:
        stream.write("\npub use engine::native_integer_if_prefixes;\n")

    costs = re.search(r"(?ms)^pub\(crate\) fn load_calibrated_fuel_costs\(\) -> FuelCosts \{.*?^\}", config)
    setup = re.search(r"(?ms)^    config\n        \.consume_fuel\(true\).*?\.set_fuel_costs\(fuel_costs\);", config)
    if costs is None or setup is None:
        raise ValueError("could not project the pinned Soroban Wasmi configuration")
    runner = root / "runner"
    (runner / "src").mkdir(parents=True)
    shutil.copyfile(wasm, runner / "samples.wasm")
    shutil.copyfile(lock_path, runner / "Cargo.lock")
    source = RUNNER + (
        f"\n{costs[0]}\n"
        "fn native_config(base: u64) -> Config {\n"
        "    let mut config = Config::default();\n"
        "    let mut fuel_costs = load_calibrated_fuel_costs();\n"
        "    fuel_costs.base = base;\n"
        f"{setup[0]}\n"
        "    config\n}\n"
    )
    (runner / "src/main.rs").write_text(source)
    (runner / "Cargo.toml").write_text(
        '[package]\nname = "soroban_wasmi_metered_integer"\nversion = "0.0.0"\nedition = "2021"\n'
        f'[dependencies]\nsoroban-wasmi = {{ path = "../{package}" }}\n'
    )
    with (root / "cargo.log").open("w") as log:
        observed = subprocess.check_output(
            ["cargo", "run", "--locked", "--offline", "--quiet"], cwd=runner, stderr=log, text=True,
        )
    (root / "observed.txt").write_text(observed)
    lines = observed.splitlines()
    prefixes = {int(line.split(" ", 2)[1]): json.loads(line.split(" ", 2)[2])
                for line in lines if line.startswith("prefix ")}
    runs = [line.split()[1:] for line in lines if line.startswith("run ")]
    if set(prefixes) != {1, 7} or len(runs) != 20:
        raise ValueError("native conditional probe did not observe every arm and gate")
    return {
        "fixture_sha256": digest(wasm.read_bytes()),
        "instruction_readers_sha256": reader_hashes,
        "probe_sha256": digest(PROBE.read_bytes()),
        "runner_sha256": digest(source.encode()),
        "lock_sha256": digest(lock_path.read_bytes()),
        "columns": ["root_fuel", "then_fuel", "else_fuel", "if_offset", "end_offset", "drop", "keep"],
        "prefixes": prefixes,
        "runs": [dict(export=name, base=int(base), supplied=int(supplied), consumed=int(consumed), result=result)
                 for name, base, supplied, consumed, result in runs],
    }


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty evidence directory: {output}")
    for option in ("dispatch", "fuel", "metered", "engine"):
        setattr(args, option, getattr(args, option).resolve())
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_bytes())
    lock = verify_lock(args.host, inventory)
    metered, native_lock = audited_metered(args, inventory, lock)
    hashes, excerpts, config = audit_sources(args, inventory)
    proof = output / "proof"
    target = proof / "NativeWasmi/MeteredIf.lean"
    dispatch_library = args.dispatch / "proof/.lake/build/lib/lean"
    shutil.copytree(dispatch_library / "NativeWasmi", target.parent)
    shutil.copyfile(args.metered / "proof/NativeWasmi/Metered.olean", target.with_name("Metered.olean"))
    shutil.copyfile(SOURCE, target)
    if [line for line in target.read_text().splitlines() if line.startswith("#audit_soroban_")] != [
        f"#audit_soroban_theorem {name}" for name in THEOREMS
    ]:
        raise ValueError("unexpected metered if theorem audit list")
    subprocess.run([
        "lake", "build", "SorobanLean.Wasm.Execution", "SorobanLean.Host.BudgetFuel", "SorobanLean.ProofAudit",
    ], cwd=ROOT, check=True)
    dependencies = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=args.dispatch / "proof", text=True,
    ).rstrip().split(os.pathsep)
    paths = [path for path in dependencies if Path(path) != dispatch_library
             and not (Path(path) / "SorobanLean/Wasm/VM.olean").exists()]
    paths.extend([str(args.fuel / "proof/.lake/build/lib/lean"), str(proof)])
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(paths)}
    subprocess.run([
        "lake", "env", "lean", f"--root={output / 'proof'}", "-o", str(target.with_suffix(".olean")), str(target),
    ], cwd=ROOT, env=env, check=True)
    witness = native_probe(args, inventory, native_lock, config, output)
    report = output / "native-wasmi-metered-if.json"
    report.write_text(json.dumps({
        "scope": "pinned-Wasmi-root-and-selected-if-arm-fuel-correspondence",
        "protocol": inventory["protocol"],
        "host_revision": inventory["host_revision"],
        "host_lock_sha256": digest(lock),
        "engine_archive_sha256": ENGINE_SHA256,
        "metered_integer_report_sha256": digest(metered.read_bytes()),
        "upstream_sources_sha256": hashes,
        "source_excerpts": excerpts,
        "proof_source_sha256": digest(SOURCE.read_bytes()),
        "checked_theorems": THEOREMS,
        "native_probe": witness,
        "boundaries": [
            "A final value-producing if/else after an i32 constant, with reachable, branchless integer arms and no locals, parameters or other Wasm instructions.",
            "Uses the checked integer lowering, extracted fuel counter and signed instruction-index relation. The selected arm reads the shared final constant pool.",
            "The root gate can reject before the condition is produced. A rejected arm retains the successful root charge, while the unselected arm contributes no fuel.",
            "The theorem assumes compiled bytecode and label addresses match the audited lowering, valid pointers and enough physical backing slots. Native arbitrary artifact-to-lowering and Soroban settlement require separate proofs.",
        ],
    }, indent=2) + "\n")
    print(report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--host", type=Path, required=True)
    parser.add_argument("--engine", type=Path, required=True)
    parser.add_argument("--dispatch", type=Path, required=True, help="checked mixed Wasmi dispatch output")
    parser.add_argument("--fuel", type=Path, required=True, help="checked extracted Wasmi fuel output")
    parser.add_argument("--metered", type=Path, required=True, help="checked metered integer output")
    parser.add_argument("--output", type=Path, required=True)
    try:
        check(parser.parse_args())
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native Wasmi metered if audit failed: {error}\n")
