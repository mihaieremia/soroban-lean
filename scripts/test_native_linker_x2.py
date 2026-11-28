#!/usr/bin/env python3
"""Check the source-pinned Protocol 30 x/2 Soroban-to-Wasmi linker boundary."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

from extract import ROOT, build_package, digest, scope_generated_discriminants
from test_native_wasmi_dispatch import read_source
from test_native_wasmi_integer import ENGINE_SHA256, verify_lock


NAME = "NativeLinkerX2"
EXAMPLE = ROOT / "examples/native-linker-x2"
ENV = "soroban-env-common/env.json"
VM = "soroban-env-host/src/vm.rs"
FUNC_INFO = "soroban-env-host/src/vm/func_info.rs"
HOST_SOURCES = {
    ENV: "1d923c53304031a6d77a5f1a555f6aca75f91a123eb1f82e53f8dbf0d2efe534",
    "soroban-env-common/src/env.rs": "d2b81cd30de3099dc714503c6d87904b38d76e5da23a70c33dc9a36e9ead3150",
    "soroban-env-macros/src/call_macro_with_all_host_functions.rs":
        "c09e407ee43ff22459be37984b927fee60e24fc649950d0c55f349030a11e52c",
    VM: "dcaa075b50bb4aa900ef1dec78a715fcdcb2e189f80d61a85cc03aa9d5676ae0",
    FUNC_INFO: "80fa97bf3e4b23155b0d52e9694d3f3351f2109f61b7a2bdf1df591f4df0d579",
    "soroban-env-host/src/vm/parsed_module.rs":
        "67900843e0903d307bbd93696950cc9943a79be6b4e55fd7a9a2fb0795e048ce",
    "soroban-env-host/src/vm/dispatch.rs":
        "6814aed8a87857b728a4a0dcffd959df516bad781875fe874ecc035e232e0eae",
}
WASMI_SOURCES = {
    "src/linker.rs": "cc0e26bc3e84dae7c3564b50666c3077e6d33fb4cf36cffab062481ea49786e8",
    "src/func/mod.rs": "2e319a37084e98d9265d5757df1a5a8341430c95c394694e30844b5e37c7ff3e",
    "src/func/into_func.rs": "34d530d7b75316cc60f62710d30b43dd21336f48b7fda274ebf857892654245c",
    "src/func/func_type.rs": "930d2be35df12ef60a38a2955f1d59d82d69910dc7fc480ca93334f5188f0f33",
}
RUST_ENTRY = "crate::vm::func_info::native_x2_link_projection"
THEOREMS = [f"{NAME}.{name}" for name in (
    "link_projection", "protocol_version_import_matches",
)]


def pinned_source(args, inventory, source):
    revision = inventory["host_revision"]
    lock = verify_lock(args.host, inventory)
    source.mkdir(parents=True)
    with tempfile.TemporaryFile() as archive:
        subprocess.run(["git", "-C", args.host, "archive", revision], stdout=archive, check=True)
        archive.seek(0)
        subprocess.run(["tar", "-xf", "-", "-C", source], stdin=archive, check=True)
    for path, expected in HOST_SOURCES.items():
        if digest(source / path) != expected:
            raise ValueError(f"unexpected pinned host source hash: {path}")
    for path, expected in WASMI_SOURCES.items():
        _, found = read_source(args.engine, f"soroban-wasmi-{inventory['wasmi']}", path, ENGINE_SHA256)
        if found != expected:
            raise ValueError(f"unexpected pinned Wasmi source hash: {path}")
    functions = [
        (module["export"], function)
        for module in json.loads((source / ENV).read_text())["modules"]
        for function in module["functions"]
    ]
    target = [(module, row) for module, row in functions if row["name"] == "get_ledger_version"]
    selected = [(module, row) for module, row in functions if (module, row["export"]) == ("x", "2")]
    if len(target) != 1 or target != selected:
        raise ValueError("the pinned x/2 host definition changed")
    module, row = target[0]
    if row["args"] or row["return"] != "U32Val" or set(row) != {"export", "name", "args", "return", "docs"}:
        raise ValueError("the pinned x/2 type or protocol range changed")
    return lock, {"module": module, **{name: value for name, value in row.items() if name != "docs"}}


def append_rust(source, destination, addition):
    path = source / destination
    path.write_bytes(path.read_bytes() + b"\n\n" + (EXAMPLE / addition).read_bytes())


def extract_projection(args, source, output, env):
    llbc = output / "projection.llbc"
    command = [
        args.charon, "cargo", "--preset=aeneas", "--sysroot", "default", "--dest-file", llbc,
        "--start-from", RUST_ENTRY, "--include", "soroban_wasmi::func::into_func",
        "--include", "wasmi_core::value::ValueType", "--include", "wasmi_core::untyped",
        "--", "-p", "soroban-env-host", "--lib", "--locked",
    ]
    with (output / "charon.log").open("w") as log:
        subprocess.run(command, cwd=source, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
    if json.loads(llbc.read_bytes())["has_errors"]:
        raise ValueError("Charon reported errors in the x/2 linker projection")
    pretty = output / "projection.llbc.txt"
    with pretty.open("w") as log:
        subprocess.run([args.charon, "pretty-print", "--include-safety",
                        "--hide-storage-statements", llbc], stdout=log, check=True)
    proof = output / "proof"
    proof.mkdir()
    code = proof / NAME / "Code"
    with (output / "aeneas.log").open("w") as log:
        subprocess.run([args.aeneas, "-backend", "lean", "-dest", proof,
                        "-subdir", f"{NAME}/Code", "-namespace", f"{NAME}.Code",
                        "-split-files", "-abort-on-error", llbc], stdout=log, stderr=subprocess.STDOUT, check=True)
    return llbc, pretty, code


def check_lean(args, output, code):
    proof = output / "proof"
    discriminants = scope_generated_discriminants(code / "Types.lean", f"{NAME}.Code")
    build_package(argparse.Namespace(name=NAME, aeneas_library=args.aeneas_library), proof)
    external = EXAMPLE / "FunsExternal.lean"
    shutil.copyfile(external, code / external.name)
    bridge = EXAMPLE / "Bridge.lean"
    audit = [line.removeprefix("#audit_soroban_theorem ") for line in bridge.read_text().splitlines()
             if line.startswith("#audit_soroban_theorem ")]
    if audit != THEOREMS:
        raise ValueError("the x/2 linker proof audits changed")
    shutil.copyfile(bridge, proof / f"{NAME}.lean")
    with (output / "lean.log").open("w") as log:
        subprocess.run(["lake", "build"], cwd=proof, stdout=log, stderr=subprocess.STDOUT, check=True)
    generated = {path.relative_to(proof).as_posix(): digest(path)
                 for path in sorted(code.rglob("*.lean")) if not path.name.endswith("_Template.lean")}
    return generated, discriminants


def packages(data):
    return {tuple(entry.get(key) for key in ("name", "version", "source", "checksum"))
            for entry in tomllib.loads(data)["package"] if entry["name"] != "native_linker_x2"}


def run_native(args, source, output, lock, env, toolchain):
    append_rust(source, VM, "probe.rs")
    runtime = output / "runtime"
    (runtime / "src").mkdir(parents=True)
    (runtime / "Cargo.toml").write_text(
        '[package]\nname = "native_linker_x2"\nversion = "0.0.0"\nedition = "2021"\n\n'
        '[dependencies]\nsoroban-env-host = { path = "../source/soroban-env-host" }\n'
    )
    (runtime / "src/main.rs").write_text(
        'fn main() -> Result<(), Box<dyn std::error::Error>> {\n'
        '    let modules = std::env::args_os().skip(1).map(std::fs::read)\n'
        '        .collect::<Result<Vec<_>, _>>()?;\n'
        '    soroban_env_host::vm::native_x2_linker_probe(&modules)\n}\n'
    )
    fixtures = output / "fixtures"
    fixtures.mkdir()
    variants = {
        "valid": (EXAMPLE / "version.wat").read_text(),
        "bad-arity": '(module (import "x" "2" (func (param i64) (result i64))))\n',
        "bad-result": '(module (import "x" "2" (func (result i32))))\n',
        "bad-module": '(module (import "X" "2" (func (result i64))))\n',
        "bad-field": '(module (import "x" "W" (func (result i64))))\n',
    }
    binaries = []
    for name, wat in variants.items():
        path = fixtures / f"{name}.wat"
        path.write_text(wat)
        wasm = path.with_suffix(".wasm")
        subprocess.run([args.wat2wasm, "--enable-annotations", path, "-o", wasm], check=True)
        binaries.append(wasm)
    (runtime / "Cargo.lock").write_bytes(lock)
    env = {**env, "RUSTUP_TOOLCHAIN": toolchain}
    with (output / "runtime.log").open("w") as log:
        subprocess.run(["cargo", "build"], cwd=runtime, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
        if not packages((runtime / "Cargo.lock").read_text()) <= packages(lock.decode()):
            raise ValueError("the linker probe resolved a package outside the host lock")
        result = subprocess.run(["cargo", "run", "--locked", "--", *binaries], cwd=runtime, env=env,
                                stdout=subprocess.PIPE, stderr=log, text=True, check=True)
    expected = [
        line for mode in ("minimal", "maximal") for line in (
            f"{mode}: x/2 () -> i64", f"{mode}: wrong arity, result, module, and field rejected"
        )
    ] + ["parsed VM: x/2 returned protocol 30"]
    if result.stdout.splitlines() != expected:
        raise ValueError("native x/2 linker decisions differ from the expected cases")
    return {"observations": expected,
            "runtime_lock_sha256": digest(runtime / "Cargo.lock"),
            "fixture_sha256": {path.name: digest(path) for path in binaries}}


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty evidence directory: {output}")
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_text())
    source = output / "source"
    lock, definition = pinned_source(args, inventory, source)
    append_rust(source, FUNC_INFO, "projection.rs")
    env = {**os.environ, "GIT_REVISION": inventory["host_revision"]}
    llbc, pretty, code = extract_projection(args, source, output, env)
    lean, discriminants = check_lean(args, output, code)
    toolchain = subprocess.check_output([args.charon, "toolchain-version"], text=True).strip()
    native = run_native(args, source, output, lock, env, toolchain)
    evidence = output / "native-linker-x2.json"
    evidence.write_text(json.dumps({
        "scope": "source-pinned-x2-symbol-and-typed-linker-projection",
        "host_revision": inventory["host_revision"],
        "host_lock_sha256": digest(source / "Cargo.lock"),
        "protocol": inventory["protocol"],
        "wasmi_archive_sha256": ENGINE_SHA256,
        "upstream_host_sources_sha256": HOST_SOURCES,
        "upstream_wasmi_sources_sha256": WASMI_SOURCES,
        "host_definition": definition,
        "native_dispatch_wrapper": "soroban_env_host::vm::dispatch::get_ledger_version",
        "native_wasmi_signature": {"params": [], "results": ["i64"]},
        "projection_rust_sha256": digest(EXAMPLE / "projection.rs"),
        "probe_rust_sha256": digest(EXAMPLE / "probe.rs"),
        "llbc_sha256": digest(llbc),
        "pretty_llbc_sha256": digest(pretty),
        "charon_sha256": digest(args.charon),
        "aeneas_sha256": digest(args.aeneas),
        "rust_toolchain": toolchain,
        "generated_lean_sha256": lean,
        "discriminant_scoping": discriminants,
        "bridge_lean_sha256": digest(EXAMPLE / "Bridge.lean"),
        "checked_theorems": THEOREMS,
        "native_probe": native,
        "interpretation_boundaries": [
            "Reviewed projection of one-character symbols and a nullary function signature",
            "Native observations exercise Wasmi lookup and instantiation for finite fixtures",
            "Wasm decoding, interning, allocation, and linker map mutation are separate proofs",
        ],
    }, indent=2) + "\n")
    print(evidence)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("host", "engine", "output", "charon", "aeneas", "aeneas-library"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    parser.add_argument("--wat2wasm", default="wat2wasm")
    args = parser.parse_args()
    for name in ("host", "engine", "charon", "aeneas", "aeneas_library"):
        setattr(args, name, getattr(args, name).resolve())
    try:
        check(args)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native x/2 linker audit failed: {error}\n")


if __name__ == "__main__":
    main()
