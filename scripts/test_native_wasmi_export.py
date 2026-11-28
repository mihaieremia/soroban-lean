#!/usr/bin/env python3
"""Check the pinned Wasmi and Soroban boundaries for a single-i64 export."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

from extract import ROOT, build_package, digest, scope_generated_discriminants
from test_native_wasmi_dispatch import read_source, require
from test_native_wasmi_integer import ARCHIVE_SHA256, ENGINE_SHA256, VERSION, verify_lock


NAME = "NativeWasmiExport"
EXAMPLE = ROOT / "examples/native-wasmi-export"
SOROBAN_VM = "soroban-env-host/src/vm.rs"
SOROBAN_VAL = "soroban-env-common/src/val.rs"
SOROBAN_ERROR = "soroban-env-common/src/error.rs"
SOROBAN_OBJECT = "soroban-env-host/src/host_object.rs"
SOURCES = {
    SOROBAN_VM: "dcaa075b50bb4aa900ef1dec78a715fcdcb2e189f80d61a85cc03aa9d5676ae0",
    SOROBAN_VAL: "c236111a028b7dcde91dfc1e816ed22f5eabe94b95499d03fccf089a73b6ef8e",
    SOROBAN_ERROR: "efd9f516f411d55dd01a22e33f3418068d82c715290382e98a5cba4f58bdc46e",
    SOROBAN_OBJECT: "f48df34cfd08f6a06c2b6a7e34e227524832648db1999792ff3f656d308e916e",
}
ENGINE_EXCERPTS = {
    "src/engine/func_builder/translator.rs": (
        "let len_params_locals = self.locals.len_registered() as usize; DropKeep::new(",
        """fn visit_return(&mut self) -> Result<(), TranslationError> {
            self.translate_if_reachable(|builder| {
                let drop_keep = builder.drop_keep_return()?;""",
    ),
    "src/engine/executor.rs": (
        """Instr::Return(drop_keep) => {
            if let ReturnOutcome::Host = self.visit_ret(drop_keep) {
                return Ok(WasmOutcome::Return);
            }
        }""",
        """fn ret(&mut self, drop_keep: DropKeep) -> ReturnOutcome {
            self.sp.drop_keep(drop_keep);
            self.sync_stack_ptr();
            match self.call_stack.pop() {
                Some(caller) => {
                    self.ip = caller.ip();
                    self.cache.update_instance(caller.instance());
                    ReturnOutcome::Wasm
                }
                None => ReturnOutcome::Host,""",
    ),
    "src/engine/stack/values/sp.rs": (
        "let drop = drop_keep.drop(); if drop == 0 { return; }",
    ),
    "src/engine/stack/values/mod.rs": (
        "let offset = new_sp.offset_from(self.base_ptr()); self.stack_ptr = offset as usize;",
        "let len = self.stack_ptr; self.stack_ptr = 0; &self.entries[0..len]",
    ),
    "src/engine/mod.rs": (
        "WasmOutcome::Return => return Ok(()),",
        "results.call_results(self.stack.values.drain())",
        "self.stack.prepare_wasm_call(wasm_func, &self.res.code_map)?; self.execute_wasm_func(ctx.as_context_mut())?;",
    ),
    "src/func/mod.rs": (
        """func_type.match_params(inputs)?;
            func_type.match_results(outputs, false)?;
            func_type.prepare_outputs(outputs);""",
    ),
    "src/func/func_type.rs": (
        """let init_values = self.results().iter().copied().map(Value::default);
            outputs.iter_mut().zip(init_values).for_each(|(output, init)| *output = init);""",
    ),
    "src/engine/traits.rs": (
        """assert_eq!(self.len(), results.len());
            self.iter_mut().zip(results).for_each(|(dst, src)| {
                *dst = src.with_type(dst.ty());
            })""",
    ),
    "src/value.rs": (
        "ValueType::I64 => Value::I64(self.into()),",
        "ValueType::I64 => Self::I64(0),",
    ),
}
HOST_EXCERPTS = {
    SOROBAN_VM: (
        """let mut wasm_ret: [wasmi::Value; 1] = [wasmi::Value::I64(0)];
            self.wasmi_store.try_borrow_mut_or_err()?.add_fuel_to_vm(host)?;""",
        """let res = func.call(&mut *self.wasmi_store.try_borrow_mut_or_err()?,
                inputs, &mut wasm_ret,);
            self.wasmi_store.try_borrow_mut_or_err()?.return_fuel_to_host(host)?;
            if let Err(e) = res {""",
        "if let Some(code) = trap.trap_code() { let err = code.into();",
        """if let Some(he) = trap.downcast::<HostError>() {
            host.log_diagnostics("VM call trapped with HostError",
                &[func_sym.to_val(), he.error.to_val()],);
            return Err(he);
        }""",
        'ScErrorType::WasmVm, ScErrorCode::InternalError, "VM trapped but propagation failed",',
        "return Err(host.error(e.into(), &msg, &[func_sym.to_val()]));",
        """host.relative_to_absolute(
            Val::try_marshal_from_value(wasm_ret[0].clone()).ok_or(ConversionError)?,
        )""",
        """self.metered_func_call(host, func_sym, wasm_args.as_slice(), treat_missing_function_as_noop,)""",
    ),
    SOROBAN_VAL: ("let v = Val::from_payload(i as u64); if v.is_good() { Some(v) }",),
    SOROBAN_OBJECT: ("pub(crate) fn relative_to_absolute(&self, val: Val) -> Result<Val, HostError> {",),
}
THEOREMS = [f"{NAME}.{name}" for name in (
    "drain_root_one", "dynamic_write_preserves_word", "marshal_preserves_word", "builtin_trap_payload",
    "settlement_failure_overrides", "accepts_written_i64", "writes_then_checks_i64", "forwards_builtin_trap",
    "forwards_host_trap", "forwards_other_error", "foreign_trap_becomes_internal_error",
    "root_return_matches_vm", "root_explicit_return_matches_vm",
)]


def archive_and_audit(args, inventory, source):
    revision = inventory["host_revision"]
    lock = verify_lock(args.host, inventory)
    source.mkdir(parents=True)
    with tempfile.TemporaryFile() as archive:
        subprocess.run(["git", "-C", args.host, "archive", revision], stdout=archive, check=True)
        archive.seek(0)
        subprocess.run(["tar", "-xf", "-", "-C", source], stdin=archive, check=True)
    for path, expected in SOURCES.items():
        if digest(source / path) != expected:
            raise ValueError(f"unexpected pinned Soroban source hash: {path}")
    spans, hashes = [], {}
    engine = f"soroban-wasmi-{inventory['wasmi']}"
    for path, excerpts in ENGINE_EXCERPTS.items():
        text, hashes[path] = read_source(args.engine, engine, path, ENGINE_SHA256)
        for excerpt in excerpts:
            require(text, path, excerpt, spans)
    text, hashes["src/untyped.rs"] = read_source(
        args.crate, f"wasmi_core-{VERSION}", "src/untyped.rs", ARCHIVE_SHA256,
    )
    require(text, "src/untyped.rs", "fn from(untyped: UntypedValue) -> Self { untyped.to_bits() as _ }", spans)
    for path, excerpts in HOST_EXCERPTS.items():
        text = (source / path).read_text()
        for excerpt in excerpts:
            require(text, path, excerpt, spans)
    return lock, hashes, spans


def append_rust(source, name):
    path = source / SOROBAN_VM
    path.write_bytes(path.read_bytes() + b"\n\n" + (EXAMPLE / name).read_bytes())


def check_lean(args, output, source, env):
    append_rust(source, "projection.rs")
    llbc = output / "export.llbc"
    command = [args.charon, "cargo", "--preset=aeneas", "--sysroot", "default", "--dest-file", llbc]
    for flag, names in (
        ("--start-from", ("crate::vm::proof_export_write_i64", "crate::vm::proof_export_finish")),
        ("--include", ("soroban_env_common::val", "soroban_env_common::error", "soroban_wasmi::value::Value",
                       "wasmi_core::trap::TrapCode", "wasmi_core::untyped",
                       "stellar_xdr::generated::sc_error_type", "stellar_xdr::generated::sc_error_code")),
        ("--opaque", ("soroban_env_common::val::_::is_good",)),
    ):
        for name in names:
            command.extend((flag, name))
    command.extend(("--", "-p", "soroban-env-host", "--lib", "--locked"))
    with (output / "charon.log").open("w") as log:
        subprocess.run(command, cwd=source, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
    if json.loads(llbc.read_bytes())["has_errors"]:
        raise ValueError("Charon reported errors in the export projection")
    pretty = output / "export.llbc.txt"
    with pretty.open("w") as log:
        subprocess.run([args.charon, "pretty-print", "--include-safety", "--hide-storage-statements", llbc],
                       stdout=log, check=True)
    proof = output / "proof"
    proof.mkdir()
    code = proof / NAME / "Code"
    with (output / "aeneas.log").open("w") as log:
        subprocess.run([args.aeneas, "-backend", "lean", "-dest", proof, "-subdir", f"{NAME}/Code",
                        "-namespace", f"{NAME}.Code", "-use-lean-modules", "false", "-split-files",
                        "-abort-on-error", llbc], stdout=log, stderr=subprocess.STDOUT, check=True)
    build_package(argparse.Namespace(name=NAME, aeneas_library=args.aeneas_library), proof)
    scoped = scope_generated_discriminants(code / "Types.lean", f"{NAME}.Code")
    for external in ("TypesExternal.lean", "FunsExternal.lean"):
        shutil.copyfile(EXAMPLE / external, code / external)
    bridge = EXAMPLE / "Bridge.lean"
    audits = [line.removeprefix("#audit_soroban_theorem ") for line in bridge.read_text().splitlines()
              if line.startswith("#audit_soroban_theorem ")]
    if audits != THEOREMS:
        raise ValueError("the export proof audits changed")
    shutil.copyfile(bridge, proof / f"{NAME}.lean")
    with (output / "lean.log").open("w") as log:
        subprocess.run(["lake", "build"], cwd=proof, stdout=log, stderr=subprocess.STDOUT, check=True)
    return {
        "llbc_sha256": digest(llbc),
        "pretty_llbc_sha256": digest(pretty),
        "lean_discriminants": scoped,
        "checked_theorems": audits,
        "generated_lean_sha256": {path.relative_to(proof).as_posix(): digest(path)
                                  for path in sorted(code.glob("*.lean"))
                                  if not path.name.endswith("_Template.lean")},
        "bridge_lean_sha256": digest(bridge),
    }


def fixtures(args, output):
    directory = output / "fixtures"
    directory.mkdir()
    metadata = r'(@custom "contractenvmetav0" "\00\00\00\00\00\00\00\1e\00\00\00\00")'
    const = "i64.const 0x8000003141592607"
    cases = {
        "explicit": f'(func (export "run") (result i64) {const} return)',
        "implicit": f'(func (export "run") (result i64) {const})',
        "invalid": '(func (export "run") (result i64) i64.const 15)',
        "unreachable": '(func (export "run") (result i64) unreachable)',
        "host-trap": '(import "x" "5" (func $fail (param i64) (result i64)))\n'
                     '(func (export "run") (result i64) i64.const 0x2a00000003 call $fail)',
        "no-result": '(func (export "run"))',
    }
    paths = []
    for kind, body in cases.items():
        path = directory / f"{kind}.wat"
        path.write_text(f"(module\n{metadata}\n{body}\n)\n")
        wasm = path.with_suffix(".wasm")
        subprocess.run([args.wat2wasm, "--enable-annotations", path, "-o", wasm], check=True)
        paths.append(wasm)
    return paths


def lock_packages(lock):
    return {tuple(entry.get(key) for key in ("name", "version", "source", "checksum"))
            for entry in tomllib.loads(lock)["package"] if entry["name"] != "native_wasmi_export"}


def check_runtime(args, output, source, lock, env):
    append_rust(source, "probe.rs")
    runtime = output / "runtime"
    (runtime / "src").mkdir(parents=True)
    (runtime / "Cargo.toml").write_text(
        '[package]\nname = "native_wasmi_export"\nversion = "0.0.0"\nedition = "2021"\n\n'
        '[dependencies]\nsoroban-env-host = { path = "../source/soroban-env-host" }\n'
    )
    (runtime / "src/main.rs").write_text(
        'fn main() -> Result<(), Box<dyn std::error::Error>> {\n'
        '    let modules = std::env::args_os().skip(1).map(std::fs::read)\n'
        '        .collect::<Result<Vec<_>, _>>()?;\n'
        '    soroban_env_host::vm::native_wasmi_export_probe(&modules)\n}\n'
    )
    binaries = fixtures(args, output)
    cargo_lock = runtime / "Cargo.lock"
    cargo_lock.write_bytes(lock)
    with (output / "runtime.log").open("w") as log:
        subprocess.run(["cargo", "build"], cwd=runtime, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
        if not lock_packages(cargo_lock.read_text()) <= lock_packages(lock.decode()):
            raise ValueError("the export probe resolved a package outside the host lock")
        ran = subprocess.run(["cargo", "run", "--locked", "--", *binaries], cwd=runtime, env=env,
                             stdout=subprocess.PIPE, stderr=log, text=True, check=True)
    expected = [
        "dynamic Wasmi: explicit and implicit returns preserve i64, trap skips writeback",
        "Soroban VM: preserves the good word, rejects invalid return and result count, propagates Wasm and host traps",
    ]
    if ran.stdout.splitlines() != expected:
        raise ValueError("unexpected native export observation")
    return {"observations": expected, "runtime_lock_sha256": digest(cargo_lock),
            "fixture_sha256": {path.name: digest(path) for path in binaries}}


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty evidence directory: {output}")
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_text())
    source = output / "source"
    lock, engine_hashes, spans = archive_and_audit(args, inventory, source)
    env = {**os.environ, "GIT_REVISION": inventory["host_revision"]}
    proof = check_lean(args, output, source, env)
    toolchain = subprocess.check_output([args.charon, "toolchain-version"], text=True).strip()
    native = check_runtime(args, output, source, lock, {**env, "RUSTUP_TOOLCHAIN": toolchain})
    evidence = output / "native-wasmi-export.json"
    evidence.write_text(json.dumps({
        "scope": "source-pinned-single-i64-export-return-and-settlement-outcome",
        "protocol": inventory["protocol"],
        "host_revision": inventory["host_revision"],
        "host_lock_sha256": digest(source / "Cargo.lock"),
        "wasmi_archive_sha256": ENGINE_SHA256,
        "wasmi_core_archive_sha256": ARCHIVE_SHA256,
        "source_excerpt_hashes": {**SOURCES, **engine_hashes},
        "source_excerpt_checks": spans,
        "tooling": {"charon_sha256": digest(args.charon), "aeneas_sha256": digest(args.aeneas),
                    "rust_toolchain": toolchain},
        "projection_rust_sha256": digest(EXAMPLE / "projection.rs"),
        "probe_rust_sha256": digest(EXAMPLE / "probe.rs"),
        **proof,
        "native_probe": native,
        "interpretation_boundaries": [
            "The native root drain model assumes DropKeep(0,1), synchronized live prefix and no suspended frame",
            "The extracted code projects the completion and the result of final settlement",
            "Val validity uses the predicate checked by test_native_value_abi.py",
            "Store borrows, diagnostic details, trap downcasting, and relative-object conversion remain interfaces",
        ],
    }, indent=2) + "\n")
    print(evidence)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("host", "engine", "crate", "output", "charon", "aeneas", "aeneas-library"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    parser.add_argument("--wat2wasm", default="wat2wasm")
    args = parser.parse_args()
    for name in ("host", "engine", "crate", "charon", "aeneas", "aeneas_library"):
        setattr(args, name, getattr(args, name).resolve())
    try:
        check(args)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native Wasmi export audit failed: {error}\n")


if __name__ == "__main__":
    main()
