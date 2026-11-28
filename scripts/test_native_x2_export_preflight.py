#!/usr/bin/env python3
"""Check the pinned Soroban VM export preflight and the exact x/2 fixture."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tomllib

from test_native_dispatch_fuel_error import XDR_SHA256, XDR_VERSION
from test_native_linker_x2 import HOST_SOURCES, ROOT, VM, digest, packages, pinned_source
from test_native_refcell_effects import CHARON_VERSION, RUST_TOOLCHAIN
from test_native_wasmi_dispatch import read_source, require
from test_native_wasmi_integer import ENGINE_SHA256
from test_native_x2_vm_execution import fixture
from wasm_lean import write_artifact_module


NAME = "NativeX2Preflight"
EXAMPLE = ROOT / "examples/native-x2-export-preflight"
SYMBOL = "soroban-env-common/src/symbol.rs"
VAL = "soroban-env-common/src/val.rs"
ERROR = "soroban-env-host/src/host/error.rs"
SOURCES = {
    SYMBOL: "8c11e956065de27f8d67d55eab1fdfacc515d31c57c3e8e30baa5d905d30d68d",
    VAL: "c236111a028b7dcde91dfc1e816ed22f5eabe94b95499d03fccf089a73b6ef8e",
    ERROR: "6d4fa87584f3dc60588f83ac2bc359f8b89f6ca2b89b6bbfc34a32f854155faa",
}
ENGINE = {
    "src/instance/mod.rs": (
        "self.exports.get(name).copied()",
        "store.as_context().store.inner.resolve_instance(self).get_export(name)",
    ),
    "src/instance/exports.rs": ("if let Self::Func(func) = self { return Some(func); } None",),
    "src/module/instantiate/mod.rs": (
        """export::ExternIdx::Func(func_index) => {
            let func_index = func_index.into_u32(); let func = builder.get_func(func_index); Extern::Func(func)
        }""",
        "builder.push_export(field, external);",
    ),
    "src/func/mod.rs": ("func_type.match_params(inputs)?; func_type.match_results(outputs, false)?;",),
}
BORROW = """fn try_borrow_or_err(&self) -> Result<Ref<'_, T>, Error> {
    self.try_borrow().map_err(|_| {
        Error::from_type_and_code(ScErrorType::Context, ScErrorCode::InternalError)
    })
}"""
LOOKUP = """let ext = match self
            .wasmi_instance
            .get_export(&*self.wasmi_store.try_borrow_or_err()?, func_ss.as_ref())"""
ERRORS = {"missing": ("WasmVm", "MissingValue"), "non_function": ("WasmVm", "UnexpectedType"),
          "argument_cap": ("WasmVm", "InvalidInput"), "read_contention": ("Context", "InternalError")}
THEOREM = f"{NAME}.extracted_preflight_matches"
FIXTURE_THEOREM = f"{NAME}.fixture_preflight"


def replace_once(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"the pinned preflight statement changed: {old}")
    return source.replace(old, new)


def enum_value(text, name):
    values = re.findall(rf"^    {name} = (\d+),$", text, re.MULTILINE)
    if len(values) != 1:
        raise ValueError(f"expected one discriminant for {name}")
    return int(values[0])


def project(args, inventory, source):
    for path, expected in SOURCES.items():
        if digest(source / path) != expected:
            raise ValueError(f"unexpected pinned host source at {path}")
    spans, archives = [], {}
    for path, excerpts in ENGINE.items():
        engine, archives[path] = read_source(args.engine, f"soroban-wasmi-{inventory['wasmi']}", path, ENGINE_SHA256)
        for excerpt in excerpts:
            require(engine, path, excerpt, spans)
    symbol = (source / SYMBOL).read_text()
    for excerpt in (
        "if let Ok(ss) = SymbolSmall::try_from(*v) { Ok(ss.into()) } else {",
        """let mut chars = [b'\\x00'; SCSYMBOL_LIMIT as usize];
            for (src, dst) in self.into_iter().zip(chars.iter_mut()) { *dst = src as u8 } SymbolStr(chars)""",
        """fn as_ref(&self) -> &str { let s: &[u8] = self.as_ref(); unsafe { str::from_utf8_unchecked(s) } }""",
    ):
        require(symbol, SYMBOL, excerpt, spans)
    require((source / ERROR).read_text(), ERROR, BORROW, spans)
    vm = (source / VM).read_text()
    start = "        // resolve the function entity to be called\n"
    end = "        // call the function\n"
    if vm.count(start) != 1 or vm.count(end) != 1:
        raise ValueError("cannot isolate the pinned immutable export preflight")
    original = vm.partition(start)[2].partition(end)[0]
    cap, = re.findall(r"^    pub const MAX_VM_ARGS: usize = (\d+);$", vm, re.MULTILINE)
    source_value = (source / VAL).read_text()
    sources = []
    for file in ("src/generated/sc_error_type.rs", "src/generated/sc_error_code.rs"):
        text, archives[file] = read_source(args.xdr, f"stellar-xdr-{XDR_VERSION}", file, XDR_SHA256)
        sources.append(text)
    kind, code = sources
    error_tag = enum_value(source_value, "Error")
    words = {name: (enum_value(code, code_name) << 32) | (enum_value(kind, kind_name) << 8) | error_tag
             for name, (kind_name, code_name) in ERRORS.items()}
    projected = replace_once(original, "let func_ss: SymbolStr = func_sym.try_into_val(host)?;", "symbol?;")
    projected = replace_once(projected, LOOKUP, "store_borrow?;\n        let ext = match exported")
    projected = replace_once(projected, "return Ok(Val::VOID.into());", "return Ok(0);")
    projected = replace_once(projected, "let func = match ext.into_func()", "let _func = match if ext { Some(()) } else { None }")
    projected = replace_once(projected, "inputs.len() > Vm::MAX_VM_ARGS", f"input_count > {cap}")
    for name in ("missing", "non_function", "argument_cap"):
        kind_name, code_name = ERRORS[name]
        pattern = (rf"host\.err\(\s*ScErrorType::{kind_name},\s*ScErrorCode::{code_name},"
                   r'\s*"[^"]+",\s*&\[func_sym\.to_val\(\)\],\s*\)')
        projected, count = re.subn(pattern, str(words[name]), projected)
        if count != 1:
            raise ValueError(f"cannot project the native error branch: {name}")
    rust = (
        "pub fn preflight(symbol: Result<(), u64>, store_borrow: Result<(), u64>, exported: Option<bool>,\n"
        "    input_count: usize, treat_missing_function_as_noop: bool) -> Result<u8, u64> {\n"
        f"{projected}        Ok(1)\n}}\n"
    )
    return rust, {"original_preflight": original, "argument_cap": int(cap), "error_words": words,
                  "source_excerpts": spans, "archive_sources_sha256": archives}


def lean_audit(args, prefix, output, rust, wasm):
    project = output / "projection"
    (project / "src").mkdir(parents=True)
    (project / "Cargo.toml").write_text('[package]\nname = "native_x2_preflight"\nversion = "0.0.0"\nedition = "2021"\n')
    root = project / "src/lib.rs"
    root.write_text(rust)
    llbc = output / "preflight.llbc"
    proof = output / "proof"
    proof.mkdir()
    with (output / "translation.log").open("w") as log:
        subprocess.run([args.charon, "cargo", "--preset=aeneas", "--sysroot", "default", "--dest-file", llbc,
                        "--start-from", "crate::preflight", "--", "--lib"], cwd=project, stdout=log,
                       stderr=subprocess.STDOUT, check=True)
        if json.loads(llbc.read_bytes())["has_errors"]:
            raise ValueError("Charon reported errors in the preflight projection")
        subprocess.run([args.aeneas, "-backend", "lean", "-dest", proof, "-namespace", f"{NAME}.Code",
                        "-subdir", f"{NAME}/Code", "-use-lean-modules", "false", "-split-files",
                        "-abort-on-error", llbc], stdout=log, stderr=subprocess.STDOUT, check=True)
    artifact = write_artifact_module(wasm.read_bytes(), proof, NAME, "ArtifactBytes")
    bridge = proof / f"{NAME}/Bridge.lean"
    shutil.copyfile(EXAMPLE / "Bridge.lean", bridge)
    audits = [line for line in bridge.read_text().splitlines() if line.startswith("#audit_soroban_")]
    if audits != [f"#audit_soroban_theorem {THEOREM}",
                  f"#audit_soroban_artifact_theorem {FIXTURE_THEOREM} for {artifact['definition']}"]:
        raise ValueError("the source and exact fixture preflight audits changed")
    env = {**os.environ, "LEAN_PATH": str(proof)}
    files = [proof / NAME / name for name in ("Code/Types.lean", "Code/Funs.lean", "ArtifactBytes.lean", "Bridge.lean")]
    with (output / "lean.log").open("w") as log:
        for file in files:
            subprocess.run(["lake", "env", "lean", f"--root={proof}", "-o", file.with_suffix(".olean"), file],
                           cwd=prefix / "ledger/ledger/proof", env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
    return {"projection_sha256": digest(root), "llbc_sha256": digest(llbc), "artifact": artifact,
            "checked_theorems": [THEOREM, FIXTURE_THEOREM],
            "lean_sources_sha256": {file.relative_to(proof).as_posix(): digest(file) for file in files}}


def native_audit(args, source, output, lock, wasm, projection, inventory):
    vm = source / VM
    vm.write_bytes(vm.read_bytes() + b"\n\n" + (EXAMPLE / "probe.rs").read_bytes())
    runtime = output / "runtime"
    (runtime / "src").mkdir(parents=True)
    (runtime / "Cargo.toml").write_text(
        '[package]\nname = "native_x2_preflight_probe"\nversion = "0.0.0"\nedition = "2021"\n\n'
        '[dependencies]\nsoroban-env-host = { path = "../source/soroban-env-host" }\n'
    )
    (runtime / "src/main.rs").write_text(
        'fn main() -> Result<(), Box<dyn std::error::Error>> {\n'
        '    let modules = std::env::args_os().skip(1).map(std::fs::read).collect::<Result<Vec<_>, _>>()?;\n'
        '    soroban_env_host::vm::native_x2_export_preflight_probe(&modules[0], &modules[1])?;\n'
        '    Ok(())\n}\n'
    )
    (runtime / "Cargo.lock").write_bytes(lock)
    wrong = output / "memory-export.wat"
    wrong.write_text('(module (@custom "contractenvmetav0" "\\00\\00\\00\\00\\00\\00\\00\\1e\\00\\00\\00\\00")\n'
                     '  (memory (export "mem") 1))\n')
    wrong_wasm = wrong.with_suffix(".wasm")
    subprocess.run([args.wat2wasm, "--enable-annotations", wrong, "-o", wrong_wasm], check=True)
    env = {**os.environ, "RUSTUP_TOOLCHAIN": RUST_TOOLCHAIN, "GIT_REVISION": inventory["host_revision"]}
    with (output / "runtime.log").open("w") as log:
        subprocess.run(["cargo", "build"], cwd=runtime, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
        resolved = {item for item in packages((runtime / "Cargo.lock").read_text()) if item[0] != "native_x2_preflight_probe"}
        if not resolved <= packages(lock.decode()):
            raise ValueError("the preflight probe resolved dependencies outside the pinned lock")
        result = subprocess.run(["cargo", "run", "--locked", "--", wasm, wrong_wasm], cwd=runtime, env=env,
                                stdout=subprocess.PIPE, stderr=log, text=True, check=True)
    (output / "native-observations.txt").write_text(result.stdout)
    words = projection["error_words"] | {"noop": enum_value((source / VAL).read_text(), "Void")}
    expected = [f"fixture name=run symbol=0x00000000037eb30e params=0 result=i64 cap={projection['argument_cap']}",
                *[f"{label} word=0x{words[label]:016x}" for label in
                  ("missing", "noop", "non_function", "argument_cap", "read_contention")],
                "early_paths wasm_iterations=0 dispatches=0 fuel_consumed=0 fuel_total=0"]
    if result.stdout.splitlines() != expected:
        raise ValueError("the native preflight observations differ from the audited source")
    return {"observations": expected, "probe_sha256": digest(EXAMPLE / "probe.rs"),
            "runtime_lock_sha256": digest(runtime / "Cargo.lock"), "memory_fixture_sha256": digest(wrong_wasm)}


def check(args):
    for key in ("prefix", "output", "charon", "aeneas"):
        setattr(args, key, getattr(args, key).resolve())
    output, prefix = args.output, args.prefix
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty evidence directory: {output}")
    if subprocess.check_output([args.charon, "version"], text=True).strip() != CHARON_VERSION:
        raise ValueError(f"use Charon {CHARON_VERSION}")
    if subprocess.check_output([args.charon, "toolchain-version"], text=True).strip() != RUST_TOOLCHAIN:
        raise ValueError(f"use Rust {RUST_TOOLCHAIN}")
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_bytes())
    prefix_report, wasm = fixture(prefix, inventory)
    source = output / "source"
    lock, binding = pinned_source(args, inventory, source)
    xdr = [(item["version"], item.get("checksum")) for item in tomllib.loads(lock.decode())["package"]
           if item["name"] == "stellar-xdr"]
    if xdr != [(XDR_VERSION, XDR_SHA256)]:
        raise ValueError("the preflight payloads require the pinned Stellar XDR dependency")
    artifact = output / "contract.wasm"
    shutil.copyfile(wasm, artifact)
    if digest(artifact) != json.loads(prefix_report.read_bytes())["artifact"]["sha256"]:
        raise ValueError("the native x/2 artifact changed during staging")
    rust, projection = project(args, inventory, source)
    native = native_audit(args, source, output, lock, artifact, projection, inventory)
    lean = lean_audit(args, prefix, output, rust, artifact)
    report = output / "native-x2-export-preflight.json"
    report.write_text(json.dumps({
        "scope": "pinned-Soroban-export-preflight-before-mutable-fuel-borrow",
        "host_revision": inventory["host_revision"], "protocol": inventory["protocol"], "host_import": binding,
        "prefix_report_sha256": digest(prefix_report), "charon_sha256": digest(args.charon),
        "aeneas_sha256": digest(args.aeneas), "host_lock_sha256": digest(source / "Cargo.lock"),
        "host_sources_sha256": HOST_SOURCES | SOURCES,
        "projection": projection, "native_probe": native, "lean_audit": lean,
        "boundaries": [
            "Starts after a successful InvokeVmFunction budget charge.",
            "The extracted control slice takes native symbol expansion, RefCell read borrow and export kind as projected inputs.",
            "Exact fixture proof derives the small-symbol bytes, decoded export and function type. Native probe checks the live lookup.",
            "Live store ownership, allocation and pointer validity remain in the Rust-side projection.",
            "The native wrapper checks the count cap. Dynamic Wasmi parameter/result checking occurs after the refill.",
        ],
    }, indent=2) + "\n")
    print(report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for argument in ("host", "engine", "xdr", "prefix", "output", "charon", "aeneas"):
        parser.add_argument(f"--{argument}", type=Path, required=True)
    parser.add_argument("--wat2wasm", default="wat2wasm")
    try:
        check(parser.parse_args())
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native x/2 preflight audit failed: {error}\n")
