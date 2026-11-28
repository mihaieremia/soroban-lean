#!/usr/bin/env python3
"""Audit the source basis and Lean correspondence for the integer dispatch fragment."""

import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import tarfile

from test_native_wasmi_integer import (
    ARCHIVE_SHA256,
    BIT_OPERATOR_MACRO,
    BIT_OPERATIONS,
    BOOL_ENCODING,
    COMPARISONS,
    CONVERSIONS,
    ENGINE_SHA256,
    EXAMPLE,
    ROOT,
    SOURCE_HASHES,
    UNARY_OPERATIONS,
    UNTYPED_SOURCE,
    VERSION,
    bit_kernels,
    check as check_kernels,
    comparison_kernels,
    conversion_kernels,
    digest,
    unary_kernels,
    verify_lock,
)


EXECUTOR = "src/engine/executor.rs"
ENGINE = "src/engine/mod.rs"
CONST_POOL = "src/engine/const_pool.rs"
STACK = "src/engine/stack/values/sp.rs"
CODE = "src/engine/code_map.rs"
TRANSLATOR = "src/engine/func_builder/translator.rs"
BYTECODE = "src/engine/bytecode/mod.rs"
THEOREMS = [
    "i32Kernel_eq",
    "i64Kernel_eq",
    "kernel_eq",
    "forwardSimulation",
    "matches_completed_run",
    "subtraction_preserves_operand_order",
    "division_by_zero_preserves_trap",
    "sample_runs",
    "i64_subtraction_observation",
    "i64_division_overflow_observation",
    "i64_samples",
    "unary_step",
    "conversion_step",
]


LOWERING_THEOREMS = [
    "narrowI64_sound",
    "visit_sound",
    "compileBody_sound",
    "compileBody_related",
    "compiled_matches_completed_run",
    "lowering_samples",
]
COMPARISON_THEOREMS = ["relation_step", "eqz_step"]
MIXED_THEOREMS = [
    "Operation.run_sound",
    "Body.run_sound",
    "compiled_matches_run",
    "run_matches_vm",
    "mixed_samples",
    "visit_pooled",
    "visit_i64_has_lowering",
    "pooled_sample",
]
CONST_POOL_THEOREMS = ["allocate_hit", "allocate_miss", "allocate_full", "allocate_room", "Extends.trans"]


def stripped(text):
    """Ignore Rust line comments and formatting in the small audited snippets."""
    return re.sub(r"\s+", "", re.sub(r"//[^\n]*", "", text))


def require(source, path, text, spans):
    """Require a unique, contiguous excerpt of the pinned source."""
    needle = stripped(text)
    if stripped(source).count(needle) != 1:
        raise ValueError(f"expected unique source excerpt in {path}: {text.strip()}")
    spans.append({"source": path, "excerpt": text.strip()})


def read_source(archive, package, filename, checksum):
    if digest(archive.read_bytes()) != checksum:
        raise ValueError(f"archive checksum differs from host lockfile: {archive}")
    with tarfile.open(archive, "r:gz") as handle:
        member = handle.extractfile(f"{package}/{filename}")
        if member is None:
            raise ValueError(f"source missing from archive: {filename}")
        data = member.read()
    return data.decode(), digest(data)


def audit_sources(args, inventory):
    engine = f"soroban-wasmi-{inventory['wasmi']}"
    files = {
        path: read_source(args.engine, engine, path, ENGINE_SHA256)
        for path in (EXECUTOR, STACK, CODE, TRANSLATOR, BYTECODE, ENGINE, CONST_POOL)
    }
    files[UNTYPED_SOURCE] = read_source(args.crate, f"wasmi_core-{VERSION}", UNTYPED_SOURCE, ARCHIVE_SHA256)
    if files[UNTYPED_SOURCE][1] != SOURCE_HASHES[UNTYPED_SOURCE]:
        raise ValueError("untyped value source differs from the kernel extraction")
    spans = []

    def at(path, *snippets):
        for snippet in snippets:
            require(files[path][0], path, snippet, spans)

    at(EXECUTOR,
       "match *self.ip.get() { Instr::LocalGet",
       "Instr::ConstRef(cref) => self.visit_const(cref),",
       """
       fn visit_const(&mut self, cref: ConstRef) {
           let value = self.const_pool.get(cref)
               .unwrap_or_else(|| unreachable!("missing constant value for const reference"));
           self.sp.push(value);
           self.next_instr()
       }
       """,
       "Instr::Const32(bytes) => self.visit_const_32(bytes),",
       "Instr::I64Const32(value) => self.visit_i64_const_32(value),",
       """
       fn visit_const_32(&mut self, bytes: [u8; 4]) {
           let bytes = u32::from_ne_bytes(bytes);
           self.sp.push(UntypedValue::from(bytes));
           self.next_instr()
       }
       """,
       """
       fn visit_i64_const_32(&mut self, value: i32) {
           let sign_extended = i64::from(value);
           self.sp.push(UntypedValue::from(sign_extended));
           self.next_instr()
       }
       """,
       """
       fn execute_binary(&mut self, f: fn(UntypedValue, UntypedValue) -> UntypedValue) {
           self.sp.eval_top2(f);
           self.next_instr()
       }
       """,
       """
       fn try_execute_binary(
           &mut self,
           f: fn(UntypedValue, UntypedValue) -> Result<UntypedValue, TrapCode>,
       ) -> Result<(), TrapCode> {
           self.sp.try_eval_top2(f)?;
           self.try_next_instr()
       }
       """,
       "fn next_instr(&mut self) { self.ip.add(1) }",
       "fn try_next_instr(&mut self) -> Result<(), TrapCode> { self.next_instr(); Ok(()) }",
       "self.execute_binary(UntypedValue::$untyped_ident)",
       "self.try_execute_binary(UntypedValue::$untyped_ident)",
       """
       fn execute_unary(&mut self, f: fn(UntypedValue) -> UntypedValue) {
           self.sp.eval_top(f);
           self.next_instr()
       }
       """,
       "self.execute_unary(UntypedValue::$untyped_ident)",
       """
       Instr::Return(drop_keep) => {
           if let ReturnOutcome::Host = self.visit_ret(drop_keep) {
               return Ok(WasmOutcome::Return);
           }
       }
       """,
       "fn visit_ret(&mut self, drop_keep: DropKeep) -> ReturnOutcome { self.ret(drop_keep) }",
       """
       fn ret(&mut self, drop_keep: DropKeep) -> ReturnOutcome {
           self.sp.drop_keep(drop_keep);
           self.sync_stack_ptr();
           match self.call_stack.pop() {
               Some(caller) => {
                   self.ip = caller.ip();
                   self.cache.update_instance(caller.instance());
                   ReturnOutcome::Wasm
               }
               None => ReturnOutcome::Host,
           }
       }
       """)
    at(STACK,
       "fn get(self) -> UntypedValue { unsafe { *self.ptr } }",
       "fn set(self, value: UntypedValue) { *unsafe { &mut *self.ptr } = value; }",
       "fn into_sub(mut self, delta: usize) -> Self { self.dec_by(delta); self }",
       "fn inc_by(&mut self, delta: usize) { self.ptr = unsafe { self.ptr.add(delta) }; }",
       "fn dec_by(&mut self, delta: usize) { self.ptr = unsafe { self.ptr.sub(delta) }; }",
       "fn push(&mut self, value: UntypedValue) { self.set(value); self.inc_by(1); }",
       "fn pop(&mut self) -> UntypedValue { self.dec_by(1); self.get() }",
       """
       fn eval_top<F>(&mut self, f: F)
       where F: FnOnce(UntypedValue) -> UntypedValue,
       {
           let last = self.into_sub(1);
           last.set(f(last.get()))
       }
       """,
       """
       fn eval_top2<F>(&mut self, f: F)
       where F: FnOnce(UntypedValue, UntypedValue) -> UntypedValue,
       {
           let rhs = self.pop();
           let last = self.into_sub(1);
           let lhs = last.get();
           last.set(f(lhs, rhs));
       }
       """,
       """
       fn try_eval_top2<F>(&mut self, f: F) -> Result<(), TrapCode>
       where F: FnOnce(UntypedValue, UntypedValue) -> Result<UntypedValue, TrapCode>,
       {
           let rhs = self.pop();
           let last = self.into_sub(1);
           let lhs = last.get();
           last.set(f(lhs, rhs)?);
           Ok(())
       }
       """,
       "let drop = drop_keep.drop(); if drop == 0 { return; }")
    at(CODE,
       "fn add(&mut self, delta: usize) { self.ptr = unsafe { self.ptr.add(delta) }; }",
       "fn get(&self) -> &Instruction { unsafe { &*self.ptr } }")
    at(UNTYPED_SOURCE,
       "fn from(untyped: UntypedValue) -> Self { untyped.to_bits() as _ }",
       "fn from(value: $prim) -> Self { Self { bits: value as $base as _ } }",
       "fn from(value: $prim) -> Self { Self { bits: value as _ } }",
       "i32 as u32,",
       "i64 as u64,",
       "pub struct UntypedValue { bits: u64, }",
       "#[derive(Debug, Copy, Clone, Default, PartialEq, Eq, PartialOrd, Ord)] #[repr(transparent)] pub struct UntypedValue",
       BOOL_ENCODING,
       "op(T::from(self)).into()",
       "op(T::from(self), T::from(rhs)).into()",
       "op(T::from(self), T::from(rhs)).map(Into::into)",
       BIT_OPERATOR_MACRO,
       *(kernel.upstream_dispatch for kernel in bit_kernels(files[UNTYPED_SOURCE][0])),
       *(kernel.upstream_dispatch for kernel in comparison_kernels(files[UNTYPED_SOURCE][0])),
       *(kernel.upstream_dispatch for kernel in unary_kernels(files[UNTYPED_SOURCE][0])),
       *(kernel.upstream_dispatch for kernel in conversion_kernels(files[UNTYPED_SOURCE][0])))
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
       """,
       """
       fn translate_binary_operation(&mut self, _value_type: ValueType, inst: Instruction,)
           -> Result<(), TranslationError> {
           self.translate_if_reachable(|builder| {
               builder.bump_fuel_consumption(builder.fuel_costs().base)?;
               builder.stack_height.pop2();
               builder.stack_height.push();
               builder.alloc.inst_builder.push_inst(inst);
               Ok(())
           })
       }
       """,
       """
       fn translate_binary_cmp(&mut self, _input_type: ValueType, inst: Instruction,)
           -> Result<(), TranslationError> {
           self.translate_if_reachable(|builder| {
               builder.bump_fuel_consumption(builder.fuel_costs().base)?;
               builder.stack_height.pop2();
               builder.stack_height.push();
               builder.alloc.inst_builder.push_inst(inst);
               Ok(())
           })
       }
       """,
       """
       fn translate_unary_cmp(&mut self, _input_type: ValueType, inst: Instruction,)
           -> Result<(), TranslationError> {
           self.translate_if_reachable(|builder| {
               builder.bump_fuel_consumption(builder.fuel_costs().base)?;
               builder.alloc.inst_builder.push_inst(inst);
               Ok(())
           })
       }
       """,
       """
       fn translate_unary_operation(&mut self, _value_type: ValueType, inst: Instruction,)
           -> Result<(), TranslationError> {
           self.translate_if_reachable(|builder| {
               builder.bump_fuel_consumption(builder.fuel_costs().base)?;
               builder.alloc.inst_builder.push_inst(inst);
               Ok(())
           })
       }
       """,
       """
       fn translate_conversion(&mut self, _input_type: ValueType, _output_type: ValueType,
           inst: Instruction,) -> Result<(), TranslationError> {
           self.translate_if_reachable(|builder| {
               builder.bump_fuel_consumption(builder.fuel_costs().base)?;
               builder.alloc.inst_builder.push_inst(inst);
               Ok(())
           })
       }
       """,
       """
       fn translate_if_reachable<F>(&mut self, translator: F) -> Result<(), TranslationError>
       where F: FnOnce(&mut Self) -> Result<(), TranslationError>,
       {
           if self.is_reachable() { translator(self)?; }
           Ok(())
       }
       """,
       "if self.alloc.control_frames.len() == 1 { self.visit_return()?; }",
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
       """,
       "let height_diff = self.height_diff(depth);",
       "current_height - origin_height",
       "let drop = height_diff - keep;",
       """
       let max_depth = self.max_depth();
       let drop_keep = self.compute_drop_keep(max_depth)?;
       let len_params_locals = self.locals.len_registered() as usize;
       DropKeep::new(drop_keep.drop() as usize + len_params_locals, drop_keep.keep() as usize,)
       """)
    at(BYTECODE,
       "ConstRef(ConstRef),",
       "fn i32_const(value: i32) -> Self { Self::Const32(value.to_ne_bytes()) }")
    at(CONST_POOL,
       "pub struct ConstRef(u32);",
       """
       impl TryFrom<usize> for ConstRef {
           type Error = TranslationError;
           fn try_from(index: usize) -> Result<Self, Self::Error> {
               match u32::try_from(index) {
                   Ok(index) => Ok(Self(index)),
                   Err(_) => Err(TranslationError::new(TranslationErrorInner::ConstRefOutOfBounds,)),
               }
           }
       }
       """,
       "fn to_usize(self) -> usize { self.0 as usize }",
       "#[derive(Debug, Default)] pub struct ConstPool { "
       "const2idx: BTreeMap<UntypedValue, ConstRef>, idx2const: Vec<UntypedValue>, }",
       """
       pub fn alloc(&mut self, value: UntypedValue) -> Result<ConstRef, TranslationError> {
           match self.const2idx.entry(value) {
               btree_map::Entry::Occupied(entry) => Ok(*entry.get()),
               btree_map::Entry::Vacant(entry) => {
                   let idx = self.idx2const.len();
                   let cref = ConstRef::try_from(idx)?;
                   entry.insert(cref);
                   self.idx2const.push(value);
                   Ok(cref)
               }
           }
       }
       """,
       "fn view(&self) -> ConstPoolView { ConstPoolView { idx2const: &self.idx2const, } }",
       """
       impl ConstPoolView<'_> {
           pub fn get(&self, cref: ConstRef) -> Option<UntypedValue> {
               self.idx2const.get(cref.to_usize()).copied()
           }
       }
       """)
    at(ENGINE,
       "const_pool: ConstPool::default(),",
       """
       pub(super) fn alloc_const(&self, value: UntypedValue) -> Result<ConstRef, TranslationError> {
           self.inner.alloc_const(value)
       }
       """,
       """
       fn alloc_const(&self, value: UntypedValue) -> Result<ConstRef, TranslationError> {
           self.res.write().const_pool.alloc(value)
       }
       """,
       """
       let const_pool = self.res.const_pool.view();
       execute_wasm(store_inner, cache, value_stack, call_stack, code_map, const_pool, &mut resource_limiter,)
       """)
    operations = [
        ("Add", "add", "i", "ArithmeticOps"), ("Sub", "sub", "i", "ArithmeticOps"),
        ("Mul", "mul", "i", "ArithmeticOps"), ("DivS", "div_s", "i", "Integer"),
        ("DivU", "div_u", "u", "Integer"), ("RemS", "rem_s", "i", "Integer"),
        ("RemU", "rem_u", "u", "Integer"),
    ]

    def at_binary(width, variant, operation, fallible, translation="translate_binary_operation"):
        propagation = "?" if fallible else ""
        at(EXECUTOR,
           f"Instr::I{width}{variant} => self.visit_i{width}_{operation}(){propagation},",
           f"fn visit_i{width}_{operation}(i{width}_{operation});")
        at(TRANSLATOR, f"""
           fn visit_i{width}_{operation}(&mut self) -> Result<(), TranslationError> {{
               self.{translation}(ValueType::I{width}, Instruction::I{width}{variant})
           }}
        """)

    def at_unary(variant, operation, translation, *types):
        arguments = ", ".join([*(f"ValueType::{ty}" for ty in types), f"Instruction::{variant}"])
        at(EXECUTOR,
           f"Instr::{variant} => self.visit_{operation}(),",
           f"fn visit_{operation}({operation});")
        at(TRANSLATOR, f"""
           fn visit_{operation}(&mut self) -> Result<(), TranslationError> {{
               self.{translation}({arguments})
           }}
        """)

    for width in (32, 64):
        for variant, operation, signedness, trait in operations:
            scalar = f"{signedness}{width}"
            fallible = trait == "Integer"
            result = "Result<Self, TrapCode>" if fallible else "Self"
            method = "try_execute_binary" if fallible else "execute_binary"
            at_binary(width, variant, operation, fallible)
            at(UNTYPED_SOURCE, f"""
               fn i{width}_{operation}(self, rhs: Self) -> {result} {{
                   self.{method}(rhs, <{scalar} as {trait}<{scalar}>>::{operation[:3]})
               }}
            """)
        for variant, operation in BIT_OPERATIONS:
            at_binary(width, variant, operation, False)
        for variant, operation in COMPARISONS:
            at_binary(width, variant, operation, False, "translate_binary_cmp")
        at_unary(f"I{width}Eqz", f"i{width}_eqz", "translate_unary_cmp", f"I{width}")
        for variant, operation, _ in UNARY_OPERATIONS:
            at_unary(f"I{width}{variant}", f"i{width}_{operation}", "translate_unary_operation", f"I{width}")
    for spec in CONVERSIONS:
        source_type = f"I{spec.operand[1:]}"
        if spec.trait == "SignExtendFrom":
            at_unary(spec.variant, spec.operation, "translate_unary_operation", source_type)
        else:
            at_unary(spec.variant, spec.operation, "translate_conversion", source_type, spec.result.upper())
    return {path: sha256 for path, (_, sha256) in files.items()}, spans


def check(args):
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_text())
    lock = verify_lock(args.host, inventory)
    sources, spans = audit_sources(args, inventory)
    check_kernels(args)

    proof = args.output.resolve() / "proof"
    module = proof / "NativeWasmi/Dispatch.lean"
    shutil.copyfile(EXAMPLE / "Dispatch.lean", module)
    lowering = proof / "NativeWasmi/Lowering.lean"
    shutil.copyfile(EXAMPLE / "Lowering.lean", lowering)
    comparison = proof / "NativeWasmi/Comparison.lean"
    shutil.copyfile(EXAMPLE / "Comparison.lean", comparison)
    mixed = proof / "NativeWasmi/Mixed.lean"
    shutil.copyfile(EXAMPLE / "Mixed.lean", mixed)
    const_pool = proof / "NativeWasmi/ConstPool.lean"
    shutil.copyfile(EXAMPLE / "ConstPool.lean", const_pool)
    theorems = [f"NativeWasmi.Dispatch.{name}" for name in THEOREMS]
    theorems.extend(f"NativeWasmi.Lowering.{name}" for name in LOWERING_THEOREMS)
    theorems.extend(f"NativeWasmi.Comparison.{name}" for name in COMPARISON_THEOREMS)
    theorems.extend(f"NativeWasmi.Mixed.{name}" for name in MIXED_THEOREMS)
    theorems.extend(f"NativeWasmi.ConstPool.{name}" for name in CONST_POOL_THEOREMS)
    audit = proof / "NativeWasmi.lean"
    with audit.open("r+") as package:
        original = package.read()
        package.seek(0)
        package.write("import NativeWasmi.Mixed\n" + original)
        for theorem in theorems:
            package.write(f"\n#audit_soroban_theorem {theorem}")
        package.write("\n")
    subprocess.run(["lake", "build"], cwd=proof, check=True)
    report = {
        "scope": "pinned-wasmi-integer-lowering-and-dispatch-model",
        "host_revision": inventory["host_revision"],
        "host_lock_sha256": digest(lock),
        "engine_archive_sha256": ENGINE_SHA256,
        "core_archive_sha256": ARCHIVE_SHA256,
        "upstream_sources_sha256": sources,
        "source_excerpts": spans,
        "dispatch_model_sha256": digest(module.read_bytes()),
        "lowering_model_sha256": digest(lowering.read_bytes()),
        "comparison_model_sha256": digest(comparison.read_bytes()),
        "mixed_model_sha256": digest(mixed.read_bytes()),
        "const_pool_model_sha256": digest(const_pool.read_bytes()),
        "kernel_report": "native-wasmi-integer.json",
        "checked_theorems": theorems,
        "source_model_boundary": (
            "Audited source-level translator, cursor and dispatch abstractions. Successful "
            "translation of an admitted decoded body establishes the initial instruction "
            "relation. Each body is straight-line and uses one integer width with no locals "
            "or parameters and one root result. i64 constants must fit a signed 32-bit "
            "immediate. Wasm decoding and validation, constant-pool compilation, pointer "
            "safety, fuel accounting, host effects and the source-to-model translation are "
            "outside the Lean proof."
        ),
        "comparison_source_model_boundary": (
            "Audited Rust comparison visitors and isolated source-level stack transitions. "
            "Each Lean comparison theorem relates one typed VM step to the native stack "
            "effect, including operand order, the zero-extended boolean word and the i32 "
            "result of i64 comparisons. Decoded comparisons start at the matched instruction. "
            "Multi-instruction mixed-width body lowering, native instruction pointers and "
            "fuel accounting are outside these two theorems."
        ),
        "unary_source_model_boundary": (
            "Audited Rust unary count visitors and one Lean stack/VM transition for a matched "
            "decoded instruction. The transition preserves operand width, the remaining stack "
            "and spare backing slots. The source audit records the cursor increment and "
            "translation-time base fuel charge."
        ),
        "conversion_source_model_boundary": (
            "Audited Rust integer conversion visitors and one Lean stack/VM transition per "
            "matched decoded instruction. The type indices track operand and result widths. "
            "The transition preserves the stack tail and spare backing slots."
        ),
        "mixed_source_model_boundary": (
            "Executable lowering of decoded straight-line integer bodies to a typed view "
            "of the audited Wasmi instructions. The view tracks operand kinds while using "
            "the native word stack and scalar-backed visitors. For a native execution that "
            "returns an outcome, the theorem transfers its root return or integer trap to a "
            "finite Lean VM run. The fragment uses an empty entry stack, a single root result "
            "and both inline and pooled i64 constants. Wasm parsing, raw pointers, control "
            "flow and metering require separate correspondence proofs."
        ),
        "const_pool_source_model_boundary": (
            "Audited ConstRef translation, engine wiring, allocation, lookup and dispatch. "
            "The proof models the BTreeMap as the inverse index of a deduplicated append-only "
            "vector. Compilation preserves every prior reference and resolves all references "
            "used by the body in the final pool. Concrete map, vector and lock implementations "
            "remain source-level abstractions."
        ),
    }
    path = args.output / "native-wasmi-dispatch.json"
    path.write_text(json.dumps(report, indent=2) + "\n")
    print(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--host", type=Path, required=True)
    parser.add_argument("--engine", type=Path, required=True, help="pinned soroban-wasmi .crate archive")
    parser.add_argument("--crate", type=Path, required=True, help="pinned wasmi_core .crate archive")
    parser.add_argument("--output", type=Path, required=True, help="empty evidence directory")
    parser.add_argument("--charon", type=Path)
    parser.add_argument("--aeneas", type=Path)
    parser.add_argument("--aeneas-library", type=Path)
    parser.add_argument("--offline", action="store_true")
    try:
        check(parser.parse_args())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native Wasmi dispatch audit failed: {error}\n")


if __name__ == "__main__":
    main()
