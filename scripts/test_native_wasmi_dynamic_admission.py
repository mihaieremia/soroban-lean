#!/usr/bin/env python3
"""Check the pinned Wasmi dynamic argument and output-buffer admission path."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tomllib

from extract import ROOT, digest
from test_native_refcell_effects import CHARON_VERSION, RUST_TOOLCHAIN
from test_native_wasmi_dispatch import read_source, require
from test_native_wasmi_integer import ENGINE_SHA256, verify_lock
from test_native_x2_vm_execution import fixture
from wasm_lean import write_artifact_module


NAME = "NativeWasmiDynamicAdmission"
EXAMPLE = ROOT / "examples/native-wasmi-dynamic-admission"
FUNC = "src/func/mod.rs"
TYPE = "src/func/func_type.rs"
ITERATOR = "core/src/iter/traits/iterator.rs"
ITERATOR_SHA256 = "6a6468cade532beaba7c8b3f0db2b3fa768a069c56b636c68fbf1b27bc7d81a0"
THEOREMS = [f"{NAME}.{name}" for name in (
    "native_checks", "output_defaults", "output_tags", "admission_preserves_or_replaces_buffer",
)]
FIXTURE_THEOREM = f"{NAME}.exact_fixture_initializes_i64"
NATIVE = [
    "input_length error=MismatchingParameterLen output_preserved=true",
    "input_type error=MismatchingParameterType output_preserved=true",
    "output_length error=MismatchingResultLen output_preserved=true",
    "defaults output=i32:0,i64:0,f32:0,f64:0,funcref:null,externref:null",
    "fixture export=run inputs=0 output=i64:0 engine_entered=false",
]
CONTROL = """.resolve_func_type_with(fn_type, |func_type| {
                func_type.match_params(inputs)?;
                func_type.match_results(outputs, false)?;
                func_type.prepare_outputs(outputs);
                Ok(())
            })"""
PARAM_LEN = """if self.params().len() != params.len() {
            return Err(FuncError::MismatchingParameterLen);
        }"""
PARAM_TYPE = """if self
            .params()
            .iter()
            .copied()
            .ne(params.iter().map(<T as Ty>::ty))
        {
            return Err(FuncError::MismatchingParameterType);
        }"""
RESULT_LEN = """if self.results().len() != results.len() {
            return Err(FuncError::MismatchingResultLen);
        }"""
TYPES = ("I32", "I64", "F32", "F64", "FuncRef", "ExternRef")
DEFAULTS = {
    "I32": "Self::I32(0)", "I64": "Self::I64(0)",
    "F32": "Self::F32(0f32.into())", "F64": "Self::F64(0f64.into())",
    "FuncRef": "Self::from(FuncRef::null())", "ExternRef": "Self::from(ExternRef::null())",
}


def source_checks(args, inventory):
    excerpts = {
        FUNC: (CONTROL, "let fn_type = self.ty_dedup(ctx.as_context());",
               "ctx.into().store.inner.resolve_func(self).ty_dedup()",
               """self.verify_and_prepare_inputs_outputs(ctx.as_context(), inputs, outputs)?;
                  ctx.as_context().store.engine().clone().execute_func(ctx.as_context_mut(), self, inputs, outputs,)?;"""),
        TYPE: (PARAM_LEN, PARAM_TYPE, RESULT_LEN,
               "pub fn params(&self) -> &[ValueType] { &self.params_results[..self.len_params] }",
               "pub fn results(&self) -> &[ValueType] { &self.params_results[self.len_params..] }",
               """if check_type && self.results().iter().copied().ne(results.iter().map(<T as Ty>::ty)) {
                    return Err(FuncError::MismatchingResultType);
                }""",
               """assert_eq!(self.results().len(), outputs.len(),
                   \"must have the same number of items in outputs as results of the function type\");""",
               "let init_values = self.results().iter().copied().map(Value::default);",
               "outputs.iter_mut().zip(init_values).for_each(|(output, init)| *output = init);",
               "impl Ty for Value { fn ty(&self) -> ValueType { self.ty() } }"),
        "src/value.rs": tuple(f"Self::{ty}(_) => ValueType::{ty}," for ty in TYPES)
            + tuple(f"ValueType::{ty} => {value}," for ty, value in DEFAULTS.items()),
        "src/func/funcref.rs": ("pub fn null() -> Self { Self::new(None).canonicalize() }",),
        "src/externref.rs": ("pub fn null() -> Self { Self { inner: None }.canonicalize() }",),
        "src/store.rs": ("self.engine.resolve_func_type(func_type, f)",),
    }
    spans, hashes = [], {}
    package = f"soroban-wasmi-{inventory['wasmi']}"
    for path, statements in excerpts.items():
        content, hashes[path] = read_source(args.engine, package, path, ENGINE_SHA256)
        for statement in statements:
            require(content, path, statement, spans)
    # The `ne` specialization in the Rust slice view compares the ordered sequence of tags.
    sysroot = Path(subprocess.check_output([args.charon, "toolchain-path"], text=True).strip())
    iterator = sysroot / "lib/rustlib/src/rust/library" / ITERATOR
    if digest(iterator) != ITERATOR_SHA256:
        raise ValueError("the pinned Rust iterator source changed")
    iterator_source = iterator.read_text()
    require(iterator_source, ITERATOR, """fn ne<I>(self, other: I) -> bool
        where I: IntoIterator, Self::Item: PartialEq<I::Item>, Self: Sized, { !self.eq(other) }""", spans)
    require(iterator_source, ITERATOR, "self.eq_by(other, |x, y| x == y)", spans)

    checked = (
        PARAM_LEN.replace("self.params().len() != params.len()", "!param_length_matches")
                 .replace("FuncError::MismatchingParameterLen", "1"),
        PARAM_TYPE.replace(PARAM_TYPE.partition("if ")[2].partition("\n        {")[0], "!param_types_match")
                  .replace("FuncError::MismatchingParameterType", "2"),
        RESULT_LEN.replace("self.results().len() != results.len()", "!result_length_matches")
                  .replace("FuncError::MismatchingResultLen", "3"),
    )
    rust = (
        "pub fn admit(param_length_matches: bool, param_types_match: bool, result_length_matches: bool)\n"
        "    -> Result<(), u8> {\n    " + "\n    ".join(checked) + "\n    Ok(())\n}\n"
    )
    return rust, {"engine_sources_sha256": hashes, "source_excerpts": spans,
                  "std_sources_sha256": {ITERATOR: ITERATOR_SHA256},
                  "projected_error_markers": {"1": "MismatchingParameterLen", "2": "MismatchingParameterType",
                                              "3": "MismatchingResultLen"}}


def check_lean(args, prefix, output, rust, wasm):
    project = output / "projection"
    (project / "src").mkdir(parents=True)
    (project / "Cargo.toml").write_text('[package]\nname = "native_dynamic_admission"\nversion = "0.0.0"\nedition = "2021"\n')
    lib = project / "src/lib.rs"
    lib.write_text(rust)
    proof = output / "proof"
    proof.mkdir()
    llbc = output / "admission.llbc"
    with (output / "translation.log").open("w") as log:
        subprocess.run([args.charon, "cargo", "--preset=aeneas", "--sysroot", "default", "--dest-file", llbc,
                        "--start-from", "crate::admit", "--", "--lib"], cwd=project, stdout=log,
                       stderr=subprocess.STDOUT, check=True)
        if json.loads(llbc.read_bytes())["has_errors"]:
            raise ValueError("Charon reported errors in the dynamic admission projection")
        subprocess.run([args.aeneas, "-backend", "lean", "-dest", proof, "-namespace", f"{NAME}.Code",
                        "-subdir", f"{NAME}/Code", "-use-lean-modules", "false", "-split-files", "-abort-on-error", llbc],
                       stdout=log, stderr=subprocess.STDOUT, check=True)
    artifact = write_artifact_module(wasm.read_bytes(), proof, NAME, "ArtifactBytes")
    bridge = proof / NAME / "Bridge.lean"
    shutil.copyfile(EXAMPLE / "Bridge.lean", bridge)
    expected = [f"#audit_soroban_theorem {name}" for name in THEOREMS] + [
        f"#audit_soroban_artifact_theorem {FIXTURE_THEOREM} for {artifact['definition']}",
    ]
    if [line for line in bridge.read_text().splitlines() if line.startswith("#audit_soroban_")] != expected:
        raise ValueError("the dynamic admission proof audit changed")
    env = {**os.environ, "LEAN_PATH": str(proof)}
    files = [proof / NAME / path for path in ("Code/Types.lean", "Code/Funs.lean", "ArtifactBytes.lean", "Bridge.lean")]
    with (output / "lean.log").open("w") as log:
        for file in files:
            subprocess.run(["lake", "env", "lean", f"--root={proof}", "-o", file.with_suffix(".olean"), file],
                           cwd=prefix / "ledger/ledger/proof", env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
    return {"projection_sha256": digest(lib), "llbc_sha256": digest(llbc), "artifact": artifact,
            "checked_theorems": [*THEOREMS, FIXTURE_THEOREM],
            "lean_sources_sha256": {file.relative_to(proof).as_posix(): digest(file) for file in files}}


def locked_dependencies(text):
    return {tuple(item.get(key) for key in ("name", "version", "source", "checksum"))
            for item in tomllib.loads(text)["package"]
            if item["name"] not in ("soroban-wasmi", "native_dynamic_admission_probe")}


def check_native(args, inventory, output, lock, wasm):
    package = f"soroban-wasmi-{inventory['wasmi']}"
    subprocess.run(["tar", "-xf", args.engine, "-C", output], check=True)
    source = output / package
    with (source / FUNC).open("ab") as entry:
        entry.write(b"\n\n" + (EXAMPLE / "probe.rs").read_bytes())
    with (source / "src/lib.rs").open("a") as entry:
        entry.write("\n#[cfg(feature = \"std\")]\npub use crate::func::native_dynamic_admission_probe;\n")
    runtime = output / "runtime"
    (runtime / "src").mkdir(parents=True)
    (runtime / "Cargo.toml").write_text(
        '[package]\nname = "native_dynamic_admission_probe"\nversion = "0.0.0"\nedition = "2021"\n\n'
        f'[dependencies]\nsoroban-wasmi = {{ path = "../{package}" }}\n'
    )
    (runtime / "src/main.rs").write_text(
        'fn main() {\n    let input = std::env::args_os().nth(1).expect("fixture path");\n'
        '    soroban_wasmi::native_dynamic_admission_probe(&std::fs::read(input).unwrap());\n}\n'
    )
    (runtime / "Cargo.lock").write_bytes(lock)
    env = {**os.environ, "RUSTUP_TOOLCHAIN": RUST_TOOLCHAIN}
    with (output / "runtime.log").open("w") as log:
        subprocess.run(["cargo", "build"], cwd=runtime, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
        if not locked_dependencies((runtime / "Cargo.lock").read_text()) <= locked_dependencies(lock.decode()):
            raise ValueError("the native dynamic verifier resolved dependencies outside the pinned lock")
        result = subprocess.run(["cargo", "run", "--locked", "--", wasm], cwd=runtime, env=env,
                                stdout=subprocess.PIPE, stderr=log, text=True, check=True)
    observations = output / "native-observations.txt"
    observations.write_text(result.stdout)
    if result.stdout.splitlines() != NATIVE:
        raise ValueError("the native Wasmi verifier observed unexpected error priority or slot initialization")
    return {"observations": NATIVE, "observations_sha256": digest(observations),
            "probe_sha256": digest(EXAMPLE / "probe.rs"), "runtime_lock_sha256": digest(runtime / "Cargo.lock")}


def check(args):
    for option in ("engine", "prefix", "output", "charon", "aeneas"):
        setattr(args, option, getattr(args, option).resolve())
    output = args.output
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty evidence directory: {output}")
    if subprocess.check_output([args.charon, "version"], text=True).strip() != CHARON_VERSION:
        raise ValueError(f"use Charon {CHARON_VERSION}")
    if subprocess.check_output([args.charon, "toolchain-version"], text=True).strip() != RUST_TOOLCHAIN:
        raise ValueError(f"use Rust {RUST_TOOLCHAIN}")
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_bytes())
    prefix_report, original = fixture(args.prefix, inventory)
    lock = verify_lock(args.host, inventory)
    rust, sources = source_checks(args, inventory)
    output.mkdir(parents=True, exist_ok=True)
    wasm = output / "contract.wasm"
    shutil.copyfile(original, wasm)
    if digest(wasm) != json.loads(prefix_report.read_bytes())["artifact"]["sha256"]:
        raise ValueError("the exact x/2 artifact changed during staging")
    native = check_native(args, inventory, output, lock, wasm)
    lean = check_lean(args, args.prefix, output, rust, wasm)
    report = output / "native-wasmi-dynamic-admission.json"
    report.write_text(json.dumps({
        "scope": "pinned-Wasmi-dynamic-function-admission-after-type-lookup",
        "host_revision": inventory["host_revision"], "protocol": inventory["protocol"],
        "prefix_report_sha256": digest(prefix_report), "wasmi_archive_sha256": ENGINE_SHA256,
        "rust_toolchain": RUST_TOOLCHAIN, "projection": sources, "lean_audit": lean,
        "native_probe": native, "charon_sha256": digest(args.charon), "aeneas_sha256": digest(args.aeneas),
        "boundaries": [
            "Live Wasmi store ownership and deduplicated function-type lookup supply the signature.",
            "The Aeneas scalar projection takes the ordered slice comparisons. The Lean buffer model uses the audited value tag, constructor-default, and mutable zip projections.",
            "Valid Rust slice storage, aliasing, and opaque native reference identities are premises of the projection.",
            "The exact fixture proof covers a caller with no arguments and one output slot. The native verifier is observed before engine execution.",
        ],
    }, indent=2) + "\n")
    print(report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for argument in ("host", "engine", "prefix", "output", "charon", "aeneas"):
        parser.add_argument(f"--{argument}", type=Path, required=True)
    try:
        check(parser.parse_args())
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native Wasmi dynamic admission audit failed: {error}\n")
