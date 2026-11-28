#!/usr/bin/env python3
"""Audit the pinned protocol-30 U256 Wasmi ABI and current-frame object conversion."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import re
import subprocess

from extract import ROOT, digest
from test_native_u256 import REVISION, archive_host, check_imports
from test_native_u256_host import check as check_host

NAME = "NativeU256Abi"
EXAMPLE = ROOT / "examples/native-u256-abi"
SOURCES = {
    "Cargo.lock": "0a92c289e8e92833a3be8d35acc40a6dcbafab608d9c357df94151041255530f",
    "soroban-env-common/env.json": "1d923c53304031a6d77a5f1a555f6aca75f91a123eb1f82e53f8dbf0d2efe534",
    "soroban-env-common/src/env.rs": "d2b81cd30de3099dc714503c6d87904b38d76e5da23a70c33dc9a36e9ead3150",
    "soroban-env-common/src/num.rs": "9242b8a3eeb918cbc602ecbb6e185b3d8bc6cacf27bb50d35c7aad767de5ff0c",
    "soroban-env-common/src/object.rs": "8241f6640f0fb0f0fa875fce49490d0fe8247c682a6eeee37391f2d93a4ec8a7",
    "soroban-env-common/src/val.rs": "c236111a028b7dcde91dfc1e816ed22f5eabe94b95499d03fccf089a73b6ef8e",
    "soroban-env-common/src/wrapper_macros.rs": "0228b5e35382d4dbca4b760f3f6a57d0a7ecbb9ffa897f16d445c82ce6e63e93",
    "soroban-env-host/src/host.rs": "29dab11703256fe8fa58cf1f76556540325a8ca55beec6f75b75539d0d74f44e",
    "soroban-env-host/src/host_object.rs": "f48df34cfd08f6a06c2b6a7e34e227524832648db1999792ff3f656d308e916e",
    "soroban-env-host/src/host/declared_size.rs": "d7dba05a3added5b195a2d3985fe7a6261055e30967cb71ccbedcafe54f91e5e",
    "soroban-env-host/src/host/error.rs": "6d4fa87584f3dc60588f83ac2bc359f8b89f6ca2b89b6bbfc34a32f854155faa",
    "soroban-env-host/src/host/frame.rs": "55fce1dfc160bdff39bb5ea7d9d57b8a7eb0edcc21d94b253544d7f0645e9221",
    "soroban-env-host/src/host/metered_clone.rs": "e987eab2736380414d73d6d353743c42410751fac027630a9172fd6e812c1469",
    "soroban-env-host/src/vm/dispatch.rs": "6814aed8a87857b728a4a0dcffd959df516bad781875fe874ecc035e232e0eae",
}
ROOTS = ("crate::vm::dispatch::u256_add", "crate::vm::dispatch::u256_checked_add")
OPAQUE = ("crate::host", "crate::budget", "crate::events", "crate::vm::fuel_refillable")
INCLUDE = (
    "crate::vm::dispatch", "crate::host_object::_::relative_to_absolute",
    "crate::host_object::_::absolute_to_relative", "crate::host_object::is_relative_object_handle",
    "crate::host_object::handle_to_index", "crate::host_object::index_to_handle",
    "crate::host::frame::_::with_current_frame_relative_object_table",
    "crate::host::frame::_::with_current_context_mut", "crate::host::frame::Frame",
    "crate::host::frame::Context", "crate::host::metered_clone::charge_heap_alloc",
    "crate::host::error::_::err_arith_overflow",
    "crate::host::{impl soroban_env_common::env::EnvBase for crate::host::Host}::check_obj_integrity",
    "crate::host::declared_size", "crate::host::_::charge_budget",
    "soroban_env_common::env", "soroban_env_common::val", "soroban_env_common::num",
    "soroban_env_common::object", "soroban_wasmi::value::Value",
)

OBJECT_SIZE = (
    "soroban_env_host::host::declared_size::{impl DeclaredSizeForMetering for Object}::DECLARED_SIZE"
)
REVIEWED = {
    'soroban_env_common::val::{Val}::is_good':
        "97c64f2f178af380b15d0a65cb15e7e029bbbdd8b7e64ad5a58e71304a563ce1",
    'soroban_env_common::object::{impl ValConvert<ConversionError> for Object}::is_val_type':
        "be818fdc1803fb074f5eebe9918b14f1892fc7ceea7266613a479df3b1603ba1",
    'soroban_env_common::env::EnvBase::check_val_integrity':
        "347445cd8c2d79e316b9f3a3663eeb7e6e2db41278bd1e0592d7e5f3f0109775",
    'soroban_env_common::env::{impl CheckedEnvArg for Val}::check_env_arg':
        "6e379c287b8ee61a645e6ad69a63059475706562bfeec931d4c65931b3797b2a",
    'soroban_env_common::env::{impl CheckedEnvArg for U256Val}::check_env_arg':
        "b0522b8611bd53c70f014e225c83c42aab69f22cbf9e167ec863d6e21cc14b6a",
    'soroban_env_common::val::{impl WasmiMarshal for Val}::marshal_from_self':
        "4e7c9e798137ac7feb93976a495942cafc4f74349bb7674eb8e37597d6d4979f",
    'soroban_env_common::num::{impl WasmiMarshal for U256Val}::marshal_from_self':
        "941cd760d268dae2ebd8be48c862fd2fabc9cf7c58621c43f711139b8e592abb",
    'soroban_env_common::val::{impl WasmiMarshal for Val}::try_marshal_from_value':
        "73e1178c503a3a452b1a22d6f1e970a55b98fb7f36ef5aad8500708984921789",
    'soroban_env_common::num::{impl ValConvert<ConversionError> for U256Val}::is_val_type':
        "aaca6b991e478610e9a5ff904afebfb34bbe64768f5c6d6f4ea7bc9c50ae3f59",
    'soroban_env_common::num::{impl WasmiMarshal for U256Val}::try_marshal_from_value':
        "822c282701a40ec766c1fbbefe40a887cf79cb5e2a94521f953d4caa718025f0",
    'soroban_env_common::object::{Object}::from_handle_and_tag':
        "e3c24c15090c342325237be6ba47a864594d123964da3654b3f3d8f04eb8526c",
    'soroban_env_host::host::declared_size::{impl DeclaredSizeForMetering for Object}::DECLARED_SIZE':
        "3457e258ef0b2ca8242622638eea9c1cb79b21e346b31c29d7f9e7a8fe3cd68f",
    'soroban_env_host::host::error::{Host}::err_arith_overflow':
        "8a2ca3c824660d8b35934e1d0ef32c0fd2d2602d86d54a7af26b8635fd16fad5",
    'soroban_env_host::host::frame::{Host}::with_current_context_mut':
        "67ae34f8a1627245d6cf3844fec29a44325462739e53a95325da12e519b40ab6",
    "soroban_env_host::host::frame::{Host}::with_current_frame_relative_object_table::{impl FnOnce<(&'_1 mut Context,), Result<U, soroban_env_host::host::error::HostError>> for soroban_env_host::host::frame::{Host}::with_current_frame_relative_object_table::{closure}<'_0, F, U>}::call_once":
        "2a3f06458da6d4aeac3fad82dfe5b25081449a1aea56f3d4b1f971ef542e6091",
    'soroban_env_host::host::frame::{Host}::with_current_frame_relative_object_table':
        "73ff18f0326c0dece742f042f8b69404962397f08c3af76780e65cac4bdbf764",
    'soroban_env_host::host::metered_clone::charge_heap_alloc':
        "880ea482a6de045e4ac51849572e234a47cd785380493fb7c443d76317640233",
    'soroban_env_host::host_object::handle_to_index':
        "c988cc71c21a835d550d663f50ff8f9a7a079ba630c0f2f79cc16212647053e1",
    'soroban_env_host::host_object::is_relative_object_handle':
        "d273d2206f0a9dbb5f72f0783e8cde466ad8b2a8360a7bedfeba360cf14957e0",
    'soroban_env_host::host::{impl EnvBase<soroban_env_host::host::error::HostError> for Host}::check_obj_integrity':
        "f306685bb9d6f5cc9bc15bd3e4f4b11e7a334a224521e4ea92bbe7aa7cbfcdb7",
    'soroban_env_host::host_object::index_to_handle':
        "9ed6cc0898324dacaf17b005692a8c3068d389907a964cdf4f835076c0773fcc",
    "soroban_env_host::host_object::{Host}::relative_to_absolute::{impl FnOnce<(&'_1 mut Vec<Object>,), Result<Option<Object>, soroban_env_host::host::error::HostError>> for soroban_env_host::host_object::{Host}::relative_to_absolute::{closure}<'_0>}::call_once":
        "0d2bd1312549feec42bfa5e592cb8bdaf9a227a23b724cc3fa9744063c36bf2c",
    'soroban_env_host::host_object::{Host}::relative_to_absolute':
        "8521120f328f6acdaed7f890eee3a758b2a53b255eb7a3d5d717865f5b1de679",
    "soroban_env_host::host_object::{Host}::absolute_to_relative::{impl FnOnce<(&'_1 mut Vec<Object>,), Result<usize, soroban_env_host::host::error::HostError>> for soroban_env_host::host_object::{Host}::absolute_to_relative::{closure}<'_0>}::call_once":
        "f9456a423307ee7e5f62d4bbf84290cd3bdbe8f4d921fa5a088839cdec097c34",
    'soroban_env_host::host_object::{Host}::absolute_to_relative':
        "fe3291c49ca251c73663fe6ca5d2989391a9c19a9cdffeba15e4a36195417d0c",
    'soroban_env_host::vm::dispatch::RelativeObjectConversion::try_marshal_from_relative_value':
        "f48968bb2923e51244df61d38b5fb4648e0da0f0b9746d63d6da395fb500a402",
    'soroban_env_host::vm::dispatch::RelativeObjectConversion::marshal_relative_from_self':
        "8c21aec0893810e6998fc83857ccadc2a58811b20ab2065e05e528b75e98b0ae",
    'soroban_env_host::vm::dispatch::{impl RelativeObjectConversion for Val}::absolute_to_relative':
        "c579422c0ed9fe8383b946867f7e3fc394ec4f2584e87a9e52cf076652121fdd",
    'soroban_env_host::vm::dispatch::{impl RelativeObjectConversion for U256Val}::relative_to_absolute':
        "d4c076077cffd541cd456f514c270261d7da5735d609f304f2ee216cc923fa14",
    'soroban_env_host::vm::dispatch::{impl RelativeObjectConversion for U256Val}::absolute_to_relative':
        "6719539603b368bfa0493770211f1dba0c00c1070f2d3e243621ba3e622893c2",
    'soroban_env_host::vm::dispatch::u256_add':
        "67cd83352242ecefaf250777397ff3762bd1172ea644311a50efcee3e575fa9e",
    'soroban_env_host::vm::dispatch::u256_checked_add':
        "6ba857ed27f3dd9e3a15c7e138944ff30cd480038b5815e9b54f599c21508f02",
}
THEOREMS = tuple(f"{NAME}.{name}" for name in (
    "decode_small",
    "decode_object",
    "reference_fields",
    "absolute_guest_rejected",
    "missing_guest_index",
    "guest_index_uses_current_slot",
    "small_operand",
    "object_operand",
    "publish_order",
    "resolve_published",
    "return_small",
    "return_void",
    "add_body_order",
    "relative_result_rejected",
    "return_object",
    "return_checked_overflow",
    "add_body_consumes_native_kernel",
))
FUNCTION_BODY = re.compile(
    r'(?m)^(?:// Full name: (?P<qualified>[^\n]+)\n)?'
    r'(?P<signature>(?:(?:extern "[^"]+"|pub|unsafe) )*fn .+(?:\nwhere(?:\n    [^\n]+)+)?)'
    r'\n\{\n(?P<body>(?:[^\n]*\n)*?)\}\n'
)


def reviewed_bodies(pretty):
    bodies = {}
    for match in FUNCTION_BODY.finditer(pretty):
        qualified, signature, body = match.groups()
        name = qualified or signature.split("fn ", 1)[1].split("<'_", 1)[0]
        if name in REVIEWED:
            normalized = f"{signature}\n{{\n{body}}}"
            if name in bodies or sha256(normalized.encode()).hexdigest() != REVIEWED[name]:
                raise ValueError(f"reviewed U256 ABI LLBC changed: {name}")
            bodies[name] = body
    missing = REVIEWED.keys() - bodies.keys()
    if missing:
        raise ValueError(f"reviewed U256 ABI LLBC bodies missing: {sorted(missing)}")
    return bodies


def extract_abi(output, args):
    output.mkdir(parents=True, exist_ok=True)
    source = output / "source"
    archive_host(args.host.resolve(), source)
    imports = {key: value for key, value in check_imports(source).items() if key in {"i/n", "i/H"}}
    for name, expected in SOURCES.items():
        if digest(source / name) != expected:
            raise ValueError(f"pinned U256 ABI source changed: {name}")
    llbc = output / "abi.llbc"
    charon = args.charon.resolve()
    env = {**os.environ, "GIT_REVISION": REVISION, "RUSTUP_TOOLCHAIN": args.rust_toolchain}
    command = [charon, "cargo", "--preset=aeneas", "--sysroot", "default", "--dest-file", llbc]
    for flag, items in (("start-from", ROOTS), ("opaque", OPAQUE), ("include", INCLUDE)):
        for item in items:
            command.extend((f"--{flag}", item))
    with (output / "charon.log").open("w") as log:
        subprocess.run([*command, "--", "-p", "soroban-env-host", "--lib", "--locked"], cwd=source,
                       env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
    if json.loads(llbc.read_bytes())["has_errors"]:
        raise ValueError("Charon reported errors in the U256 ABI LLBC")
    pretty = subprocess.check_output(
        [charon, "pretty-print", "--include-safety", "--hide-storage-statements", llbc], text=True,
    )
    (output / "abi.llbc.txt").write_text(pretty)
    with (output / "aeneas-direct.log").open("w") as log:
        direct = subprocess.run([args.aeneas.resolve(), "-backend", "lean", "-abort-on-error", "-dest",
                                 output / "direct", llbc], stdout=log, stderr=subprocess.STDOUT, check=False)
    bodies = reviewed_bodies(pretty)
    sizes = re.findall(r"_0 = const (\d+)u64\n", bodies[OBJECT_SIZE])
    if len(sizes) != 1:
        raise ValueError("could not read Object's declared allocation size")
    return imports, int(sizes[0]), direct.returncode


def build_bridge(output, host_output, allocation_bytes):
    proof = host_output / "proof"
    directory = output / "lean"
    generated = directory / NAME / "Reviewed.lean"
    generated.parent.mkdir(parents=True)
    generated.write_text(
        f"namespace {NAME}.Reviewed\n"
        f"def relativeAllocationBytes : UInt64 := {allocation_bytes}\n"
        f"end {NAME}.Reviewed\n"
    )

    bridge = EXAMPLE / "Bridge.lean"
    audited = tuple(line.removeprefix("#audit_soroban_theorem ") for line in bridge.read_text().splitlines()
                    if line.startswith("#audit_soroban_theorem "))
    if audited != THEOREMS:
        raise ValueError("the U256 ABI theorem audit list changed")
    search_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=proof, text=True).strip()
    env = {**os.environ, "LEAN_PATH": os.pathsep.join((str(directory), search_path))}
    subprocess.run(["lean", "--root=" + str(directory), "-o", generated.with_suffix(".olean"), generated],
                   cwd=proof, env=env, check=True)
    subprocess.run(["lean", bridge], cwd=proof, env=env, check=True)
    return digest(generated)


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty output directory: {output}")
    imports, allocation_bytes, direct_exit = extract_abi(output, args)
    host_output = output / "typed-host"
    check_host(argparse.Namespace(**{**vars(args), "output": host_output}))
    host_report = host_output / "native-u256-host.json"
    typed = json.loads(host_report.read_text())
    required = "NativeU256Host.add_consumes_checked_kernel"
    if typed["host_revision"] != REVISION or required not in typed["checked_theorems"]:
        raise ValueError("the native Host proof did not audit the linked U256 addition")
    generated = build_bridge(output, host_output, allocation_bytes)
    report = {
        "scope": "reviewed-llbc-u256-add-dispatch-argument-and-return-body",
        "host_revision": REVISION,
        "imports": imports,
        "source_sha256": SOURCES,
        "reviewed_bodies_sha256": REVIEWED,
        "llbc_sha256": digest(output / "abi.llbc"),
        "llbc_text_sha256": digest(output / "abi.llbc.txt"),
        "charon_sha256": digest(args.charon.resolve()),
        "aeneas_direct_exit_status": direct_exit,
        "aeneas_direct_log_sha256": digest(output / "aeneas-direct.log"),
        "typed_host_report_sha256": digest(host_report),
        "relative_allocation_bytes": allocation_bytes,
        "generated_lean_sha256": generated,
        "bridge_sha256": digest(EXAMPLE / "Bridge.lean"),
        "checked_theorems": THEOREMS,
        "assumptions": [
            "Tracing and diagnostics are disabled, and HostError conversion retains its type and code.",
            "The body starts after the protocol checks, fuel settlement and dispatch charge, "
            "and ends before caller recovery and fuel refill.",
            "The frame projection represents the accessible current ContractVM table, with canonical "
            "absolute entries and valid referents; frame borrowing and Vec operations use the reviewed "
            "table semantics and normal allocator behavior.",
            "The typed Host theorem uses object indices below 2^31; relative lookup round trips "
            "also require this bound because U32 left shift wraps.",
        ],
    }
    path = output / "native-u256-abi.json"
    path.write_text(json.dumps(report, indent=2) + "\n")
    print(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("host", "output", "ethnum-crate", "charon", "aeneas", "aeneas-library"):
        parser.add_argument(f"--{option}", type=Path, required=True)
    parser.add_argument("--rust-toolchain", default="nightly-2026-09-17")
    args = parser.parse_args()
    try:
        check(args)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native U256 ABI audit failed: {error}\n")


if __name__ == "__main__":
    main()
