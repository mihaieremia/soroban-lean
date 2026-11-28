#!/usr/bin/env python3
"""Check pinned metering of a straight-line mixed integer Wasmi function."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tomllib

from test_native_wasmi_dispatch import read_source, require
from test_native_wasmi_fuel import HOST_FUEL_CONFIG, HOST_FUEL_CONFIG_SHA256
from test_native_wasmi_integer import ARCHIVE_SHA256, ENGINE_SHA256, EXAMPLE, ROOT, digest, verify_lock


SOURCE = EXAMPLE / "Metered.lean"
WAT = EXAMPLE / "MeteredSamples.wat"
PROBE = EXAMPLE / "MeteredProbe.rs"
THEOREMS = [f"NativeWasmi.Metered.{name}" for name in (
    "bodyCharge_exact", "charge_exact", "compile_charge", "invoke_projects", "metered_matches_vm",
    "compiled_matches_vm",
)]
TRANSLATOR = "src/engine/func_builder/translator.rs"
FUEL = "src/engine/bytecode/utils.rs"
BC = "src/engine/bytecode/mod.rs"
BUILDER = "src/engine/func_builder/inst_builder.rs"
CONFIG = "src/engine/config.rs"
EXECUTOR = "src/engine/executor.rs"
STORE = "src/store.rs"


def audit_sources(args, inventory):
    engine = f"soroban-wasmi-{inventory['wasmi']}"
    files = {file: read_source(args.engine, engine, file, ENGINE_SHA256)
             for file in (TRANSLATOR, FUEL, BC, BUILDER, CONFIG, EXECUTOR, STORE)}
    raw_config = subprocess.check_output([
        "git", "-C", str(args.host), "show", f"{inventory['host_revision']}:{HOST_FUEL_CONFIG}",
    ])
    if digest(raw_config) != HOST_FUEL_CONFIG_SHA256:
        raise ValueError("the pinned Soroban Wasmi fuel configuration changed")
    files[HOST_FUEL_CONFIG] = (raw_config.decode(), digest(raw_config))
    excerpts = []

    def at(file, *fragments):
        for fragment in fragments:
            require(files[file][0], file, fragment, excerpts)

    at(TRANSLATOR,
       """
       let consume_fuel = self.is_fuel_metering_enabled().then(|| {
           self.alloc.inst_builder.push_inst(self.make_consume_fuel_base())
       });
       let block_frame = BlockControlFrame::new(block_type, end_label, 0, consume_fuel);
       self.alloc.control_frames.push_frame(block_frame);
       """,
       """
       fn make_consume_fuel_base(&self) -> Instruction {
           Instruction::consume_fuel(self.fuel_costs().base).expect("base fuel costs must be valid")
       }
       """,
       """
       self.bump_fuel_consumption(
           self.fuel_costs().fuel_for_locals(u64::from(self.locals.len_registered())),
       )?;
       """,
       """
       if let Some(instr) = self.consume_fuel_instr() {
           self.alloc.inst_builder.bump_fuel_consumption(instr, delta)?;
       }
       """,
       """
       let max_depth = self.max_depth();
       let drop_keep = self.compute_drop_keep(max_depth)?;
       let len_params_locals = self.locals.len_registered() as usize;
       DropKeep::new(drop_keep.drop() as usize + len_params_locals, drop_keep.keep() as usize,)
       """,
       "if self.alloc.control_frames.len() == 1 { self.visit_return()?; } else {",
       """
       fn visit_return(&mut self) -> Result<(), TranslationError> {
           self.translate_if_reachable(|builder| {
               let drop_keep = builder.drop_keep_return()?;
               builder.bump_fuel_consumption(builder.fuel_costs().base)?;
               builder.bump_fuel_consumption(builder.fuel_costs().fuel_for_drop_keep(drop_keep))?;
               builder.alloc.inst_builder.push_inst(Instruction::Return(drop_keep));
               builder.reachable = false;
               Ok(())
           })
       }
       """)
    at(TRANSLATOR,
       """
       fn visit_i32_const(&mut self, value: i32) -> Result<(), TranslationError> {
           self.translate_if_reachable(|builder| {
               builder.bump_fuel_consumption(builder.fuel_costs().base)?;
               builder.stack_height.push();
               builder.alloc.inst_builder.push_inst(Instruction::i32_const(value));
               Ok(())
           })
       }
       """,
       """
       fn visit_i64_const(&mut self, value: i64) -> Result<(), TranslationError> {
           match i32::try_from(value) {
               Ok(value) => self.translate_if_reachable(|builder| {
                   builder.bump_fuel_consumption(builder.fuel_costs().base)?;
                   builder.stack_height.push();
                   builder.alloc.inst_builder.push_inst(Instruction::I64Const32(value));
                   Ok(())
               }),
               Err(_) => self.translate_const_ref(value),
           }
       }
       """,
       """
       fn translate_const_ref<T>(&mut self, value: T) -> Result<(), TranslationError>
       where T: Into<UntypedValue>,
       {
           self.translate_if_reachable(|builder| {
               builder.bump_fuel_consumption(builder.fuel_costs().base)?;
               let value = value.into();
               builder.stack_height.push();
               let cref = builder.engine().alloc_const(value)?;
               builder.alloc.inst_builder.push_inst(Instruction::ConstRef(cref));
               Ok(())
           })
       }
       """)
    for name, arguments, height_update in (
        ("translate_unary_cmp", "_input_type: ValueType,", ""),
        ("translate_binary_cmp", "_input_type: ValueType,", "builder.stack_height.pop2(); builder.stack_height.push();"),
        ("translate_unary_operation", "_value_type: ValueType,", ""),
        ("translate_binary_operation", "_value_type: ValueType,", "builder.stack_height.pop2(); builder.stack_height.push();"),
        ("translate_conversion", "_input_type: ValueType, _output_type: ValueType,", ""),
    ):
        at(TRANSLATOR, f"""
        fn {name}(&mut self, {arguments} inst: Instruction,) -> Result<(), TranslationError> {{
            self.translate_if_reachable(|builder| {{
                builder.bump_fuel_consumption(builder.fuel_costs().base)?;
                {height_update}
                builder.alloc.inst_builder.push_inst(inst);
                Ok(())
            }})
        }}
        """)
    at(CONFIG, """
        pub fn fuel_for_drop_keep(&self, drop_keep: DropKeep) -> u64 {
            if drop_keep.drop() == 0 { return 0; }
            Self::costs_per(u64::from(drop_keep.keep()), self.branch_kept_per_fuel)
        }
    """,
       "Self::costs_per(locals, self.func_locals_per_fuel)",
       "NonZeroU64::new(items_per_fuel).map(|items_per_fuel| len_items / items_per_fuel).unwrap_or(0)")
    at(BUILDER, "self.insts[instr.into_usize()].bump_fuel_consumption(delta)")
    at(BC, "Self::ConsumeFuel(block_fuel) => block_fuel.bump_by(delta),")
    at(FUEL,
       "pub struct BlockFuel(u32);",
       """
       let new_amount = self.to_u64().checked_add(amount)
           .ok_or(TranslationErrorInner::BlockFuelOutOfBounds)
           .map_err(TranslationError::new)?;
       self.0 = u32::try_from(new_amount).map_err(|_| TranslationErrorInner::BlockFuelOutOfBounds)
           .map_err(TranslationError::new)?;
       """)
    at(EXECUTOR,
       "Instr::ConsumeFuel(block_fuel) => self.visit_consume_fuel(block_fuel)?,",
       """
       fn visit_consume_fuel(&mut self, block_fuel: BlockFuel) -> Result<(), TrapCode> {
           self.ctx.fuel_mut().consume_fuel(block_fuel.to_u64())?;
           self.try_next_instr()
       }
       """)
    at(STORE,
       "self.remaining = self.remaining.checked_sub(delta).ok_or(TrapCode::OutOfFuel)?; Ok(self.remaining)")
    at(HOST_FUEL_CONFIG, "fuel_costs.base = 1;", ".consume_fuel(true)", ".set_fuel_costs(fuel_costs);")
    return {path: sha256 for path, (_, sha256) in files.items()}, excerpts, raw_config.decode()


def audited_inputs(args, inventory, lock):
    reports = {
        "integer_dispatch": args.dispatch / "native-wasmi-dispatch.json",
        "fuel_counter": args.fuel / "native-wasmi-fuel.json",
    }
    dispatch, fuel = (json.loads(path.read_bytes()) for path in reports.values())
    for data in (dispatch, fuel):
        if data["host_revision"] != inventory["host_revision"] or data["host_lock_sha256"] != digest(lock):
            raise ValueError("dependency evidence has a different pinned host or lockfile")
    if (dispatch["engine_archive_sha256"] != ENGINE_SHA256 or
        dispatch["core_archive_sha256"] != ARCHIVE_SHA256 or
        fuel["wasmi_archive_sha256"] != ENGINE_SHA256):
        raise ValueError("dependency evidence has a different pinned Wasmi archive")
    required = {
        "NativeWasmi.Mixed.compiled_matches_run",
        "NativeWasmi.Mixed.Body.run_sound",
        "NativeWasmi.Mixed.visit_pooled",
    }
    if not required <= set(dispatch["checked_theorems"]):
        raise ValueError("expected the checked mixed integer lowering")
    extraction = json.loads((args.fuel / fuel["extraction_report"]).read_bytes())
    if "NativeWasmiFuel.Bridge.consume_fuel_projects" not in extraction["checked_theorems"]:
        raise ValueError("expected the extracted Wasmi counter projection")
    for model in (EXAMPLE / "Mixed.lean", args.dispatch / "proof/NativeWasmi/Mixed.lean"):
        if digest(model.read_bytes()) != dispatch["mixed_model_sha256"]:
            raise ValueError(f"mixed lowering source changed: {model}")
    fuel_bridge = "NativeWasmiFuel/Bridge.lean"
    repo_bridge = ROOT / "examples/native-wasmi-fuel/Bridge.lean"
    if (args.fuel / "proof" / fuel_bridge).read_bytes() != repo_bridge.read_bytes():
        raise ValueError("the imported fuel bridge differs from the pinned source model")
    return {key: digest(path.read_bytes()) for key, path in reports.items()}


def native_probe(args, inventory, lock, config, output):
    runner = output / "native-probe"
    runner.mkdir()
    wasm = runner / "samples.wasm"
    subprocess.run(["wat2wasm", str(WAT), "-o", str(wasm)], check=True)
    engine = f"soroban-wasmi-{inventory['wasmi']}"
    subprocess.run(["tar", "-xf", str(args.engine.resolve()), "-C", str(runner)], check=True)
    crate = runner / "runner"
    (crate / "src").mkdir(parents=True)
    shutil.copyfile(wasm, crate / "samples.wasm")
    costs = re.search(r"(?ms)^pub\(crate\) fn load_calibrated_fuel_costs\(\) -> FuelCosts \{.*?^\}", config)
    setup = re.search(r"(?ms)^    config\n        \.consume_fuel\(true\).*?\.set_fuel_costs\(fuel_costs\);", config)
    if costs is None or setup is None:
        raise ValueError("could not project the pinned Soroban Wasmi configuration")
    source = PROBE.read_text() + (
        "\nuse soroban_wasmi::{Config, FuelCosts, FuelConsumptionMode};\n"
        f"{costs[0]}\n"
        "fn native_config(base: u64) -> Config {\n"
        "    let mut config = Config::default();\n"
        "    let mut fuel_costs = load_calibrated_fuel_costs();\n"
        "    fuel_costs.base = base;\n"
        f"{setup[0]}\n"
        "    config\n}\n"
    )
    (crate / "src/main.rs").write_text(source)
    (crate / "Cargo.toml").write_text(
        '[package]\nname = "soroban_wasmi_metered_integer"\nversion = "0.0.0"\nedition = "2021"\n'
        f'[dependencies]\nsoroban-wasmi = {{ path = "../{engine}" }}\n'
    )
    (crate / "Cargo.lock").write_bytes(lock)

    def dependencies(data):
        return {(row["name"], row["version"], row.get("source"), row.get("checksum"))
                for row in tomllib.loads(data.decode())["package"]
                if row["name"] not in ("soroban-wasmi", "soroban_wasmi_metered_integer")}

    with (runner / "cargo.log").open("w") as build:
        subprocess.run(["cargo", "build", "--offline"], cwd=crate, stdout=build, stderr=subprocess.STDOUT, check=True)
        native_lock = (crate / "Cargo.lock").read_bytes()
        if not dependencies(native_lock) <= dependencies(lock):
            raise ValueError("native integer probe resolved dependencies outside the host lock")
        observation = subprocess.check_output(
            ["cargo", "run", "--locked", "--offline", "--quiet"], cwd=crate, stderr=build, text=True,
        )
    (runner / "observed.txt").write_text(observation)
    rows = [line.split() for line in observation.splitlines()]
    if len(rows) != 12:
        raise ValueError("native probe did not evaluate both functions at both costs and all three thresholds")
    return {
        "fixture_sha256": digest(wasm.read_bytes()),
        "wat_sha256": digest(WAT.read_bytes()),
        "source_sha256": digest(source.encode()),
        "lock_sha256": digest(native_lock),
        "records": [dict(export=name, base=int(base), supplied=int(supplied),
                         consumed=int(consumed), result=result)
                    for name, base, supplied, consumed, result in rows],
    }


def audit_lean(args, output):
    target = output / "proof/NativeWasmi/Metered.lean"
    target.parent.mkdir(parents=True)
    shutil.copyfile(SOURCE, target)
    audit_lines = [line for line in target.read_text().splitlines() if line.startswith("#audit_soroban_")]
    if audit_lines != [f"#audit_soroban_theorem {theorem}" for theorem in THEOREMS]:
        raise ValueError("unexpected metered-integer Lean audit list")
    subprocess.run([
        "lake", "build", "SorobanLean.Wasm.Execution", "SorobanLean.Host.BudgetFuel", "SorobanLean.ProofAudit",
    ], cwd=ROOT, check=True)
    dependencies = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=args.dispatch / "proof", text=True,
    ).rstrip().split(os.pathsep)
    paths = [path for path in dependencies if not (Path(path) / "SorobanLean/Wasm/VM.olean").exists()]
    paths.append(str(args.fuel / "proof/.lake/build/lib/lean"))
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(paths)}
    subprocess.run([
        "lake", "env", "lean", f"--root={output / 'proof'}", "-o", str(target.with_suffix(".olean")), str(target),
    ], cwd=ROOT, env=env, check=True)


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty evidence directory: {output}")
    args.dispatch = args.dispatch.resolve()
    args.fuel = args.fuel.resolve()
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_bytes())
    lock = verify_lock(args.host, inventory)
    input_reports = audited_inputs(args, inventory, lock)
    sources, excerpts, config = audit_sources(args, inventory)
    audit_lean(args, output)
    witness = native_probe(args, inventory, lock, config, output)
    path = output / "native-wasmi-metered-integer.json"
    path.write_text(json.dumps({
        "scope": "pinned-Wasmi-metered-mixed-integer-root",
        "protocol": inventory["protocol"],
        "host_revision": inventory["host_revision"],
        "host_lock_sha256": digest(lock),
        "engine_archive_sha256": ENGINE_SHA256,
        "input_reports_sha256": input_reports,
        "model_sha256": digest(SOURCE.read_bytes()),
        "upstream_sources_sha256": sources,
        "source_excerpts": excerpts,
        "checked_theorems": THEOREMS,
        "native_probe": witness,
        "boundaries": [
            "One reachable root block with an empty entry stack, no parameters or locals, and one i32 or i64 result.",
            "Composition with checked Mixed lowering and extracted Fuel::consume_fuel. The Lean evaluator step bound is separate from Wasmi fuel.",
            "The compiled body, final constant pool and native stack resources must match the source-level model.",
            "Multi-block fuel emission, dynamic Wasmi resource charges, allocator and pointer behavior, and Soroban host fuel settlement require separate proofs.",
        ],
    }, indent=2) + "\n")
    print(path)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--host", type=Path, required=True)
    parser.add_argument("--engine", type=Path, required=True, help="pinned soroban-wasmi archive")
    parser.add_argument("--dispatch", type=Path, required=True, help="checked mixed Wasmi dispatch output")
    parser.add_argument("--fuel", type=Path, required=True, help="checked extracted Wasmi fuel output")
    parser.add_argument("--output", type=Path, required=True)
    try:
        check(parser.parse_args())
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native Wasmi metered integer audit failed: {error}\n")
