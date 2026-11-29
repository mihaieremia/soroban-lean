#!/usr/bin/env python3
"""Replay the reviewed precise-drop LLBC prefix shared by call and try_call."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from extract import executable
from test_native_refcell_effects import CHARON_VERSION, RUST_TOOLCHAIN


ROOT = Path(__file__).resolve().parents[1]
HOST = Path("soroban-env-host/src/host.rs")
FRAME = Path("soroban-env-host/src/host/frame.rs")
ENV = Path("soroban-env-common/env.json")
WRAPPER = """
#[allow(dead_code)]
pub(crate) fn native_contract_call_projection(
    host: &Host,
    caller: &mut VmCaller<Host>,
    contract: AddressObject,
    function: Symbol,
    args: VecObject,
    recover: bool,
) -> Result<Val, HostError> {
    if recover {
        <Host as VmCallerEnv>::try_call(host, caller, contract, function, args)
    } else {
        <Host as VmCallerEnv>::call(host, caller, contract, function, args)
    }
}
"""
ENTRY = "crate::host::native_contract_call_projection"
INCLUDES = (
    ENTRY,
    "crate::host::_::call",
    "crate::host::_::try_call",
    "crate::host::error::_::is_recoverable",
    "crate::host::frame::_::default_external_call",
    "crate::host::frame::CallParams",
    "soroban_env_common::error::_::is_type",
    "soroban_env_common::error::_::is_code",
    "soroban_env_common::error::_::from_type_and_code",
)
THEOREMS = [f"NativeContractCall.InputOrder.{name}" for name in (
    "call_and_try_call_exports",
    "vector_error_precedes_address",
    "address_error_precedes_child",
    "dispatch_uses_decoded_inputs_and_external_params",
)]

FRAME_SHA256 = "55fce1dfc160bdff39bb5ea7d9d57b8a7eb0edcc21d94b253544d7f0645e9221"
STD_SOURCES = {
    "core/src/result.rs": "7f23a9f38da4fc06aaee76066e468d51d4da279f2325f44a8335186420f9ee6c",
    "core/src/convert/mod.rs": "aaab13973fa234bb93098ae621f3d22dd1a052744f12cf3190cef77c90f1dc4c",
    "alloc/src/vec/mod.rs": "d5e1d700f953dfa118a2686b90271013151e2f8c718f1e07c41cfda33d6b336e",
}
REVIEWED_DECLARATIONS = {
    "core::result::Result":
        "b08eca0384c7e75f2019de35af0480e0924542c261bc9cf52ccda1724302c4ee",
    "core::convert::{impl From<T> for T}::from":
        "07abb837fceefea4452be4d41f37863ebdcfaba38fdf04eb4491696bb00f7cd1",
    "core::ops::control_flow::ControlFlow":
        "f7df86a78ca4110c2aefbe19ba4ea5d7f0804e7caa09e82ad4b89c8f2cd0c892",
    "core::result::{impl Try for Result<T, E>[TraitClause0, TraitClause1, TraitClause2, TraitClause3]}::branch":
        "8a2cde510039b73bf42b6d2a1400dd5ade7f0ff4dbea4951a1eab738020db7bc",
    "core::result::{impl FromResidual<Result<!, E>[{built_in impl Sized for !}, TraitClause1, {built_in impl Destruct for !}, TraitClause5]> for Result<T, F>[TraitClause0, TraitClause2, TraitClause4, TraitClause6]}::from_residual":
        "4770200d56cb75786cf3e2770d436ec5ab98de7bc2784d6bc88a11713177ad6a",
    "alloc::vec::{Vec<T, A>[TraitClause0, TraitClause1, TraitClause2, TraitClause3, TraitClause4]}::as_slice":
        "eef7a70b305c1ccd53f4d29710fe534620a5f561dbfe0724445f54920a4d4b7a",
    "soroban_env_host::host::conversion::{Host}::call_args_from_obj":
        "6543e2bb647d9786f4228941c12104c17c8e5298253caf29e380a5812936ccb8",
    "soroban_env_host::host::data_helper::{Host}::contract_id_from_address":
        "9ccf5309804ea6435a7fdb6daebe7a9e3c6355f7e58e9d36cadaa9ce45bef740",
    "soroban_env_host::host::frame::ContractReentryMode":
        "f7321579d85209bdd6883ed6045e1a7f64aa4dc211142a00470c6cae2edadcc7",
    "soroban_env_host::host::frame::CallParams":
        "746ad1ecad03cb9b28ba7d75907cffb1b4fe58ce6cfc170213eb032904aee0f5",
    "soroban_env_host::host::frame::{CallParams}::default_external_call":
        "c2a38ec2adb69d84c1a049bd987cd5a287d8b5ea2c28de8d257158d088e8e30a",
    "soroban_env_host::host::frame::{Host}::call_n_internal":
        "377503e1747013f13aa16a827d3cf08149a2b950d7f19c531124064c54a9f994",
    "soroban_env_host::host::{impl VmCallerEnv for Host}::call":
        "dbdf5abfff6f8464adbaf217371796056009591ca986e9fafa020197dcaf083d",
    "soroban_env_host::host::{impl VmCallerEnv for Host}::try_call":
        "b27714629c0fbe1764f3293013dcebdbd695849770494c59ef1700ca78eef5c9",
    "soroban_env_host::host::native_contract_call_projection":
        "03b525f51c90f838fc831fdb267a04b41aeddf43aa23d670512c3d9e4f0182ce",
}


def audit_imports(path):
    functions = [(module["export"], function["export"], function["name"], function["args"], function["return"])
                 for module in json.loads(path.read_bytes())["modules"]
                 for function in module["functions"] if function["name"] in ("call", "try_call")]
    arguments = [{"name": name, "type": type_} for name, type_ in (
        ("contract", "AddressObject"), ("func", "Symbol"), ("args", "VecObject"),
    )]
    if functions != [("d", "_", "call", arguments, "Val"), ("d", "0", "try_call", arguments, "Val")]:
        raise ValueError("unexpected native contract call exports")
    return functions


def declaration(text, name):
    marker = f"// Full name: {name}\n"
    if text.count(marker) != 1:
        raise ValueError(f"reviewed LLBC declaration absent or ambiguous: {name}")
    return text.split(marker, 1)[1].split("\n// Full name:", 1)[0].strip()


def audit_declarations(text):
    for name, expected in REVIEWED_DECLARATIONS.items():
        if sha256(declaration(text, name).encode()).hexdigest() != expected:
            raise ValueError(f"reviewed LLBC declaration changed: {name}")


def archive_source(host, revision, source, wrapper=WRAPPER):
    source.mkdir(parents=True)
    with tempfile.TemporaryFile() as archive:
        subprocess.run(["git", "-C", host, "archive", revision], stdout=archive, check=True)
        archive.seek(0)
        subprocess.run(["tar", "-xf", "-", "-C", source], stdin=archive, check=True)
    if sha256((source / FRAME).read_bytes()).hexdigest() != FRAME_SHA256:
        raise ValueError("reviewed native frame source changed")
    imports = audit_imports(source / ENV)
    with (source / HOST).open("a") as file:
        file.write(wrapper)
    return imports


def check(args):
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    if any(output.iterdir()):
        raise ValueError(f"choose an empty evidence directory: {output}")
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_bytes())
    revision = inventory["host_revision"]
    charon = executable(args.charon, "charon")
    for command, expected in (("version", CHARON_VERSION), ("toolchain-version", RUST_TOOLCHAIN)):
        if subprocess.check_output([charon, command], text=True).strip() != expected:
            raise ValueError(f"unexpected Charon {command}, expected {expected}")
    sysroot = Path(subprocess.check_output([charon, "toolchain-path"], text=True).strip())
    stdlib = sysroot / "lib/rustlib/src/rust/library"
    for source, expected in STD_SOURCES.items():
        if sha256((stdlib / source).read_bytes()).hexdigest() != expected:
            raise ValueError(f"pinned Rust standard library source changed: {source}")
    source = output / "source"
    imports = archive_source(args.host, revision, source)
    llbc = output / "call.llbc"
    command = [charon, "cargo", "--precise-drops", "--sysroot", "default", "--dest-file", llbc,
               "--start-from", ENTRY, "--opaque", "crate"]
    for item in INCLUDES:
        command.extend(("--include", item))
    with (output / "extraction.log").open("w") as log:
        subprocess.run([*command, "--", "-p", "soroban-env-host", "--lib", "--locked"],
                       cwd=source, env={**os.environ, "GIT_REVISION": revision},
                       stdout=log, stderr=subprocess.STDOUT, check=True)
    if json.loads(llbc.read_bytes())["has_errors"]:
        raise ValueError("Charon recorded extraction errors")
    pretty = subprocess.check_output([charon, "pretty-print", "--include-safety", "--hide-storage-statements", llbc])
    (output / "call.llbc.txt").write_bytes(pretty)
    audit_declarations(pretty.decode())

    proof = output / "InputOrder.lean"
    shutil.copyfile(ROOT / "examples/native-contract-call/InputOrder.lean", proof)
    directives = [line.split()[1] for line in proof.read_text().splitlines()
                  if line.startswith("#audit_soroban_theorem ")]
    if directives != THEOREMS:
        raise ValueError("native contract call proof audits changed")
    subprocess.run(["lake", "build", "SorobanLean.Host.GuestCall", "SorobanLean.ProofAudit"], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", f"--root={output}", "-o", proof.with_suffix(".olean"), proof],
                   cwd=ROOT, check=True)
    report = output / "native-contract-call-inputs.json"
    report.write_text(json.dumps({
        "scope": "reviewed-llbc-normal-return-prefix-after-typed-admission",
        "boundaries": ["abstract vector and address decoders", "before child entry",
                       "excludes wrapper admission, destructors, and unwinding"],
        "host_revision": revision,
        "protocol": inventory["protocol"],
        "charon_version": CHARON_VERSION,
        "rust_toolchain": RUST_TOOLCHAIN,
        "exports": imports,
        "reviewed_llbc_sha256": REVIEWED_DECLARATIONS,
        "frame_source_sha256": FRAME_SHA256,
        "stdlib_sources_sha256": STD_SOURCES,
        "proof_sha256": sha256(proof.read_bytes()).hexdigest(),
        "checked_theorems": directives,
    }, indent=2) + "\n")
    print(report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--host", required=True, type=lambda value: Path(value).resolve())
    parser.add_argument("--charon", type=Path)
    parser.add_argument("--output", required=True, type=Path)
    check(parser.parse_args())
