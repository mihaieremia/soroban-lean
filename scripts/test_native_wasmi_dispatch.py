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
    ENGINE_SHA256,
    EXAMPLE,
    ROOT,
    SOURCE_HASHES,
    VERSION,
    check as check_kernels,
    digest,
    verify_lock,
)


EXECUTOR = "src/engine/executor.rs"
STACK = "src/engine/stack/values/sp.rs"
CODE = "src/engine/code_map.rs"
CORE = "src/untyped.rs"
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
]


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
        for path in (EXECUTOR, STACK, CODE)
    }
    files[CORE] = read_source(args.crate, f"wasmi_core-{VERSION}", CORE, ARCHIVE_SHA256)
    if files[CORE][1] != SOURCE_HASHES[CORE]:
        raise ValueError("untyped value source differs from the kernel extraction")
    spans = []

    def at(path, *snippets):
        for snippet in snippets:
            require(files[path][0], path, snippet, spans)

    at(EXECUTOR,
       "match *self.ip.get() { Instr::LocalGet",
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
    at(CORE,
       "fn from(untyped: UntypedValue) -> Self { untyped.to_bits() as _ }",
       "fn from(value: $prim) -> Self { Self { bits: value as $base as _ } }",
       "fn from(value: $prim) -> Self { Self { bits: value as _ } }",
       "i32 as u32,",
       "i64 as u64,",
       "op(T::from(self), T::from(rhs)).into()",
       "op(T::from(self), T::from(rhs)).map(Into::into)")
    operations = [
        ("Add", "add", "i", "ArithmeticOps"), ("Sub", "sub", "i", "ArithmeticOps"),
        ("Mul", "mul", "i", "ArithmeticOps"), ("DivS", "div_s", "i", "Integer"),
        ("DivU", "div_u", "u", "Integer"), ("RemS", "rem_s", "i", "Integer"),
        ("RemU", "rem_u", "u", "Integer"),
    ]
    for width in (32, 64):
        for variant, operation, signedness, trait in operations:
            scalar = f"{signedness}{width}"
            fallible = trait == "Integer"
            propagation = "?" if fallible else ""
            result = "Result<Self, TrapCode>" if fallible else "Self"
            method = "try_execute_binary" if fallible else "execute_binary"
            at(EXECUTOR,
               f"Instr::I{width}{variant} => self.visit_i{width}_{operation}(){propagation},",
               f"fn visit_i{width}_{operation}(i{width}_{operation});")
            at(CORE, f"""
               fn i{width}_{operation}(self, rhs: Self) -> {result} {{
                   self.{method}(rhs, <{scalar} as {trait}<{scalar}>>::{operation[:3]})
               }}
            """)
    return {path: sha256 for path, (_, sha256) in files.items()}, spans


def check(args):
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_text())
    lock = verify_lock(args.host, inventory)
    sources, spans = audit_sources(args, inventory)
    check_kernels(args)

    proof = args.output.resolve() / "proof"
    module = proof / "NativeWasmi/Dispatch.lean"
    shutil.copyfile(EXAMPLE / "Dispatch.lean", module)
    theorems = [f"NativeWasmi.Dispatch.{name}" for name in THEOREMS]
    audit = proof / "NativeWasmi.lean"
    with audit.open("r+") as package:
        original = package.read()
        package.seek(0)
        package.write("import NativeWasmi.Dispatch\n" + original)
        for theorem in theorems:
            package.write(f"\n#audit_soroban_theorem {theorem}")
        package.write("\n")
    subprocess.run(["lake", "build"], cwd=proof, check=True)
    report = {
        "scope": "pinned-wasmi-integer-dispatch-cursor-model",
        "host_revision": inventory["host_revision"],
        "host_lock_sha256": digest(lock),
        "engine_archive_sha256": ENGINE_SHA256,
        "core_archive_sha256": ARCHIVE_SHA256,
        "upstream_sources_sha256": sources,
        "source_excerpts": spans,
        "dispatch_model_sha256": digest(module.read_bytes()),
        "kernel_report": "native-wasmi-integer.json",
        "checked_theorems": theorems,
        "source_model_boundary": (
            "Audited source-level cursor and dispatch abstraction. The Lean proof starts at "
            "paired lowered bytecode and decoded Wasm states, with valid stack and instruction "
            "pointer backing. Each fragment uses one integer width. i64 constants use Wasmi’s "
            "signed 32-bit immediate encoding. Return is the root, zero-drop, one-result case. "
            "The source-to-model "
            "translation is reviewed by inspection. Compilation, raw pointer safety, native fuel, "
            "and host effects are outside the fragment."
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
