#!/usr/bin/env python3
"""Audit the pinned U256 addition host paths over checked kernel and budget receipts."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

from extract import ROOT, build_package, digest
from test_native_refcell_effects import check as check_refcell
from test_native_u256 import HOST_RS, REVISION, archive_host, check as check_kernel, check_imports


EXAMPLE = ROOT / "examples/native-u256-host"
NAME = "NativeU256Host"
ROOTS = tuple(f"proof_u256_{name}" for name in ("add", "checked_add", "object_pieces", "allocate"))
PARTS = tuple(f"obj_to_u256_{suffix}" for suffix in ("hi_hi", "hi_lo", "lo_hi", "lo_lo"))
SOURCES = {
    "soroban-env-host/src/host_object.rs": "f48df34cfd08f6a06c2b6a7e34e227524832648db1999792ff3f656d308e916e",
    "soroban-env-host/src/host/declared_size.rs": "d7dba05a3added5b195a2d3985fe7a6261055e30967cb71ccbedcafe54f91e5e",
    "soroban-env-host/src/host/metered_clone.rs": "e987eab2736380414d73d6d353743c42410751fac027630a9172fd6e812c1469",
    "soroban-env-host/src/host/error.rs": "6d4fa87584f3dc60588f83ac2bc359f8b89f6ca2b89b6bbfc34a32f854155faa",
    "soroban-env-common/src/env.rs": "d2b81cd30de3099dc714503c6d87904b38d76e5da23a70c33dc9a36e9ead3150",
    "soroban-env-common/src/vmcaller_env.rs": "ea4fba3d54f89bdaacb93ba6132955f6b9fb4d78e4d07890adee5cdb6f6da1d8",
    "soroban-env-common/src/convert.rs": "0ec5cb77ee4849bd270ce7ad629c793e921246f7f26e9c5d12bc6f412214b5ab",
    "soroban-env-common/src/val.rs": "c236111a028b7dcde91dfc1e816ed22f5eabe94b95499d03fccf089a73b6ef8e",
    "soroban-env-common/src/wrapper_macros.rs": "0228b5e35382d4dbca4b760f3f6a57d0a7ecbb9ffa897f16d445c82ce6e63e93",
}
HOST = "soroban_env_host::host::"
HOST_OBJECT = "soroban_env_host::host_object::"
VM_TRAIT = HOST + "{impl VmCallerEnv<Host, HostError> for Host}::"
OBJECT_SIZE = HOST + "declared_size::{impl DeclaredSizeForMetering for HostObject}::DECLARED_SIZE"
VISIT = HOST_OBJECT + "{Host}::visit_obj_untyped"
HEAP = HOST + "metered_clone::charge_heap_alloc"
OPAQUE = ("crate::host", "crate::events", "crate::budget")
INCLUDE = (
    *(f"crate::host::{root}" for root in ROOTS),
    *(f"crate::host::{{impl soroban_env_common::vmcaller_env::VmCallerEnv for crate::host::Host}}::{method}"
      for method in ("u256_add", "u256_checked_add", *PARTS, "obj_from_u256_pieces")),
    "crate::host::{impl soroban_env_common::env::EnvBase for crate::host::Host}::check_obj_integrity",
    "crate::host::_::charge_budget", "crate::host::metered_clone::charge_heap_alloc", "crate::host::declared_size",
    "soroban_env_common::convert", "soroban_env_common::num", "soroban_env_common::val",
    "soroban_env_common::vmcaller_env", "soroban_env_common::env",
)
THEOREMS = tuple(f"{NAME}.{name}" for name in (
    "charge_meter", "absoluteReference_index", "add_order", "read_small", "reassemble", "read_object_order",
    "object_validation", "read_object_piece", "encode_small", "encode_object", "trapping_rejects",
    "nullable_returns_void", "kernel_result", "add_consumes_checked_kernel", "object_pieces_recover_value",
))
WRAPPERS = b"""
#[allow(dead_code)]
pub(crate) fn proof_u256_add(host: &Host, caller: &mut VmCaller<Host>, lhs: U256Val, rhs: U256Val) -> Result<U256Val, HostError> {
    VmCallerEnv::u256_add(host, caller, lhs, rhs)
}

#[allow(dead_code)]
pub(crate) fn proof_u256_checked_add(host: &Host, caller: &mut VmCaller<Host>, lhs: U256Val, rhs: U256Val) -> Result<Val, HostError> {
    VmCallerEnv::u256_checked_add(host, caller, lhs, rhs)
}

#[allow(dead_code)]
pub(crate) fn proof_u256_object_pieces(host: &Host, caller: &mut VmCaller<Host>, obj: U256Object) -> Result<(u64, u64, u64, u64), HostError> {
    let hh = VmCallerEnv::obj_to_u256_hi_hi(host, caller, obj)?;
    let hl = VmCallerEnv::obj_to_u256_hi_lo(host, caller, obj)?;
    let lh = VmCallerEnv::obj_to_u256_lo_hi(host, caller, obj)?;
    let ll = VmCallerEnv::obj_to_u256_lo_lo(host, caller, obj)?;
    Ok((hh, hl, lh, ll))
}

#[allow(dead_code)]
pub(crate) fn proof_u256_allocate(host: &Host, caller: &mut VmCaller<Host>, hh: u64, hl: u64, lh: u64, ll: u64) -> Result<U256Object, HostError> {
    VmCallerEnv::obj_from_u256_pieces(host, caller, hh, hl, lh, ll)
}
"""

REVIEWED = {
    'soroban_env_host::host::proof_u256_add':
        "63d33e4d0a4454165a04cfe2fd2febb9bb3e1682b3c641de8cb8bf004a123988",
    'soroban_env_host::host::proof_u256_checked_add':
        "237009f379f587e6bb6c60dfa3065c01a9958238b593809ce1bb849e2f4d6bc4",
    'soroban_env_host::host::proof_u256_object_pieces':
        "f57da3b2ab1c49f78a1d8954bcd8ae678dc66a050d04562b4844a0976c23bc3d",
    'soroban_env_host::host::proof_u256_allocate':
        "6bd52243e4ff9ecaed08a902866669d624d64d8aafa0cd4fd9ca0435d5306246",
    'soroban_env_host::host::{impl VmCallerEnv<Host, HostError> for Host}::u256_add':
        "2a180001b596728ee21be386d1dd072ee123eabf66d79ffda86f09940e8baf95",
    'soroban_env_host::host::{impl VmCallerEnv<Host, HostError> for Host}::u256_checked_add':
        "cf010a1e615d253292fdf27d299ce3cb23bc7b9bc5077cd34685f819d557d4b3",
    'soroban_env_host::host::{impl VmCallerEnv<Host, HostError> for Host}::obj_to_u256_hi_hi':
        "13d77394417df93f9cf8e9ad638d2c3502ac6d90f76356a5e73c4f1f92547b57",
    'soroban_env_host::host::{impl VmCallerEnv<Host, HostError> for Host}::obj_to_u256_hi_lo':
        "6a78b2a02fdde6186a10d9d60650aad2943c753273f5b4c6c715091846fc3d28",
    'soroban_env_host::host::{impl VmCallerEnv<Host, HostError> for Host}::obj_to_u256_lo_hi':
        "78833eafd86b4c274493e39bccc7e38df23d03827a5a9bf5594efa6cb0476f7b",
    'soroban_env_host::host::{impl VmCallerEnv<Host, HostError> for Host}::obj_to_u256_lo_lo':
        "cde99c2df655c87d91ce30fd1868c2a2efe3b50061e5d771da375157feea8e1e",
    'soroban_env_host::host::{impl VmCallerEnv<Host, HostError> for Host}::obj_from_u256_pieces':
        "a4006c747c770a49768596b020103bd5efde7fa8f77a5da548ad4b1cf32b3b62",
    "soroban_env_host::host::{impl VmCallerEnv<Host, HostError> for Host}::u256_add::{impl FnOnce<(), HostError> for impl_VmCallerEnv_for_Host::u256_add::{closure}<'_0, '_1, '_2>}::call_once":
        "dd3da8ed732b8788179ed9bfe67f50c79279e4d94d4ef9be705a86922e21fec8",
    'soroban_env_common::vmcaller_env::{impl Env<Clause0_Clause0_Error> for T}::obj_to_u256_hi_hi':
        "c73fdd16cc08d9db8e30ac9d28ea80283d6e390b67c4c4384302180c59559663",
    'soroban_env_common::vmcaller_env::{impl Env<Clause0_Clause0_Error> for T}::obj_to_u256_hi_lo':
        "93bb39f266c1791489ab3de27b61e50506788ffec58765dcfe8b8461f5fab9dc",
    'soroban_env_common::vmcaller_env::{impl Env<Clause0_Clause0_Error> for T}::obj_to_u256_lo_hi':
        "3707daac61fcab114460cced2409aba974b8dc19c0b05dfc6da0875f65a452b1",
    'soroban_env_common::vmcaller_env::{impl Env<Clause0_Clause0_Error> for T}::obj_to_u256_lo_lo':
        "a7b47439014579708fe5cd22696402099bd06f8c085401b29f0a063973b188d3",
    'soroban_env_common::vmcaller_env::{impl Env<Clause0_Clause0_Error> for T}::obj_from_u256_pieces':
        "249a32d448bc466cb1c1f4f392010a3a49484f1fbf55cabc56201726d33e7e2d",
    'soroban_env_common::env::EnvBase::check_val_integrity':
        "75b36548ffaa53db803a4eec4241908bfd5abc432cf1fb62aab8bcb3faf98c60",
    'soroban_env_common::env::{impl CheckedEnvArg for U256Object}::check_env_arg':
        "c9196322fad4e13c6e9aa38e7581fe8a419f65fcf11b3724ce6415d4d7dd03c8",
    'soroban_env_host::host::{impl EnvBase<HostError> for Host}::check_obj_integrity':
        "a67bc9afc45e8fc3e35c705a94fd72aeb924b3151dcec08c15b77a76dc6d9b30",
    "soroban_env_host::host::{impl EnvBase<HostError> for Host}::check_obj_integrity::{impl FnOnce<(&'_2 HostObject,), Result<(), HostError>> for impl_EnvBase_for_Host::check_obj_integrity::{closure}<'_0, '_1>}::call_once":
        "e0cb1bc2a2a7ef4769abe0619b8fd100165790b84c242d27c2142c8929354112",
    'soroban_env_common::convert::{impl TryIntoVal<E, T, Clause1_Error, Clause0_Clause0_Error> for U}::try_into_val':
        "bd97e2a4a982cc753f2346fe7e4ef8525c2800afaf32c83e04bcda314895cc3a",
    'soroban_env_common::convert::{impl TryFromVal<E, Val, soroban_env_common::error::Error, Clause0_Clause0_Error> for U256}::try_from_val':
        "0acf2e2e5a6ba5b2a6d534678e1134fcd661bd68134b39f2090dab27e82f8e4c",
    'soroban_env_common::convert::{impl TryFromVal<E, U256, soroban_env_common::error::Error, Clause0_Clause0_Error> for U256Val}::try_from_val':
        "5676e318862eb55b7130d1b722b751909f6343f88eb60ca6da041b623131c5a6",
    'soroban_env_common::num::{impl From<U256Small> for U256}::from':
        "9ce36e8a56d784bf2ec8d2e57a45f49525cb0b7219e46785ba086b5c504f28b1",
    'soroban_env_common::num::{impl TryFrom<Val, ConversionError> for U256Small}::try_from':
        "1191348560dd09962f4413bdbd4b131c4735135cef0149d4f651241003c20f98",
    'soroban_env_common::num::{impl TryFrom<Val, ConversionError> for U256Object}::try_from':
        "691947bee17a304ff67f88934aa5ce7d29e5c3ca5556bcd2189e5500e29b9b32",
    'soroban_env_common::num::{impl TryFrom<U256, ConversionError> for U256Small}::try_from':
        "bf16a2a1c8cd3a7f16dc47288ae96560289758bf0878248a2dc325da7743bfe6",
    'soroban_env_common::num::u256_from_pieces':
        "94e198e1cbcaf15cb1ca1d39f4b429b54cffd5605ac8c63935c568e18109f1eb",
    'soroban_env_common::num::u256_into_pieces':
        "4efeabb06a05ed4a2d751aa6e0059a390d6e82ba64725d035d9fa5efb7274504",
    'soroban_env_common::num::is_small_u64':
        "ce5b55fac33cb8104842c792b7aeb8f02204ca292ee9c312011a05d90a295374",
    'soroban_env_common::num::is_small_u256':
        "86ac884191aa841a5db3bee9c275a61dbbe4f13c2e4f1795f4c84ccca7cda724",
    'soroban_env_common::val::{Val}::get_body':
        "0756f96f4f7e0da00e4e7391d872902a0c16e6cb402cd90441977ec72adb8f41",
    'soroban_env_common::val::{Val}::from_body_and_tag':
        "fdcb4577c5150361e6d7f32ff1aabf1e159563bfad841424a8b986afe371d09f",
    'soroban_env_host::host_object::is_relative_object_handle':
        "67149ecff7f7b8da1eaa06297298a92d71ed6a82efd51c4b63dc802e3ee94106",
    'soroban_env_host::host_object::index_to_handle':
        "e755d96e9e5dd889510f54e8d0ae7a69fd7a143dc6de57f53d787fbaea5fb7b2",
    'soroban_env_host::host_object::handle_to_index':
        "1f67c44a2833cc4eef6c0461b8485325f2b7e285bc3f5704f653d0e9c15e0b9c",
    'soroban_env_host::host_object::{Host}::visit_obj':
        "2a21ff9626a5bc19c98e7f793adcaf659a029fe31b653e2d7ace4b5f8358de82",
    'soroban_env_host::host_object::{Host}::visit_obj_untyped':
        "8da3382b7adeb89720dcdadbe44888b4bb6de0a80ca87281eb2764a70d278723",
    'soroban_env_host::host_object::{Host}::add_host_object':
        "20ace7ffcfe2eb502c8d0d0247ab8b8ca4907078c704621aed6b95c5d0722837",
    'soroban_env_host::host_object::{impl HostObjectType<U256Object> for U256}::inject':
        "227273b49789c7fd1f75e43a4463a08645af30114e93683052ca7b62f9a4dd00",
    'soroban_env_host::host_object::{impl HostObjectType<U256Object> for U256}::try_extract':
        "53d18d07ee30ea249ee8ae0c441bfe8780df233c75f94597fed67adf6c6b1538",
    'soroban_env_host::host::{Host}::charge_budget':
        "d753d45699c806475633259249ec03941b1a824aa69de4878d2b3b1d50e6cd61",
    'soroban_env_host::host::metered_clone::charge_heap_alloc':
        "5469cb1e6587095768459b31a1b66c9cba5c010dca461234c9e92851d0c0d13a",
    'soroban_env_host::host::declared_size::{impl DeclaredSizeForMetering for HostObject}::DECLARED_SIZE':
        "d061adcd4d51d6decc4bd7277ab8f1af0ff7d01bfd0c39bc0ba0cd3630ba5640",
}


def reviewed_bodies(pretty):
    bodies = {}
    for name, expected in REVIEWED.items():
        marker = f"// Full name: {name}\n"
        blocks = pretty.split(marker)[1:]
        if name == OBJECT_SIZE:
            blocks = [block for block in blocks if block.startswith("pub fn ")]
        if len(blocks) != 1:
            raise ValueError(f"expected one reviewed U256 host body: {name}")
        body, closing, _ = blocks[0].partition("\n}\n")
        header = body.partition("\n{\n")[0]
        if not closing or "= <opaque>" in header or hashlib.sha256((body + closing).encode()).hexdigest() != expected:
            raise ValueError(f"reviewed U256 host LLBC drifted: {name}")
        bodies[name] = body
    return bodies


def read_parameters(bodies):
    def cost(name):
        kinds = re.findall(r"= ContractCostType::(\w+)", bodies[name])
        if len(kinds) != 1:
            raise ValueError(f"expected one cost type in {name}")
        return kinds[0]

    add = cost(VM_TRAIT + "u256_add")
    if cost(VM_TRAIT + "u256_checked_add") != add:
        raise ValueError("the two U256 add variants use different cost types")
    sizes = re.findall(r"_0 = const (\d+)u64\n", bodies[OBJECT_SIZE])
    if len(sizes) != 1:
        raise ValueError("could not read HostObject's declared metering size")
    return {"addCost": add, "visitCost": cost(VISIT), "allocationCost": cost(HEAP), "allocationBytes": int(sizes[0])}


def extract_host(source, output, args):
    host = args.host.resolve()
    archive_host(host, source)
    for name, expected in SOURCES.items():
        if digest(source / name) != expected:
            raise ValueError(f"pinned U256 host source drifted: {name}")
    imports = {key: value for key, value in check_imports(source).items() if key in {"i/n", "i/H"}}
    entry = source / HOST_RS
    entry.write_bytes(entry.read_bytes() + WRAPPERS)
    charon = args.charon.resolve()
    llbc = output / "host.llbc"
    command = [charon, "cargo", "--preset=aeneas", "--sysroot", "default", "--dest-file", llbc]
    for flag, items in (("start-from", (f"crate::host::{root}" for root in ROOTS)),
                        ("opaque", OPAQUE), ("include", INCLUDE)):
        for item in items:
            command.extend((f"--{flag}", item))
    env = {**os.environ, "GIT_REVISION": REVISION, "RUSTUP_TOOLCHAIN": args.rust_toolchain}
    with (output / "charon.log").open("w") as log:
        subprocess.run([*command, "--", "-p", "soroban-env-host", "--lib", "--locked"], cwd=source, env=env,
                       stdout=log, stderr=subprocess.STDOUT, check=True)
    if json.loads(llbc.read_bytes())["has_errors"]:
        raise ValueError("Charon reported errors in the U256 host LLBC")
    pretty = subprocess.check_output(
        [charon, "pretty-print", "--include-safety", "--hide-storage-statements", llbc], text=True,
    )
    (output / "host.llbc.txt").write_text(pretty)
    parameters = read_parameters(reviewed_bodies(pretty))
    return imports, parameters, digest(entry)


def assemble(output, args, parameters):
    kernel = output / "kernel"
    refcell = output / "refcell"
    check_kernel(argparse.Namespace(**{**vars(args), "output": kernel}))
    check_refcell(argparse.Namespace(**{**vars(args), "output": refcell}))
    proof = output / "proof"
    kernel_proof = kernel / "proof"
    budget_proof = refcell / "native-budget/proof"
    shutil.copytree(kernel_proof / "NativeU256", proof / "NativeU256")
    shutil.copyfile(kernel_proof / "NativeU256.lean", proof / "NativeU256.lean")
    shutil.copytree(budget_proof / "NativeBudget", proof / "NativeBudget")
    reviewed = proof / NAME / "Reviewed.lean"
    reviewed.parent.mkdir()
    reviewed.write_text(
        "import NativeBudget.Code.Types\n"
        f"namespace {NAME}.Reviewed\n"
        "open NativeBudget.Code.stellar_xdr.generated.contract_cost_type (ContractCostType)\n"
        + "".join(f"def {key} : ContractCostType := .{value}\n"
                  for key, value in parameters.items() if key.endswith("Cost"))
        + f"def allocationBytes : UInt64 := {parameters['allocationBytes']}\n"
        f"end {NAME}.Reviewed\n"
    )
    bridge = EXAMPLE / "Bridge.lean"
    audit = tuple(line.removeprefix("#audit_soroban_theorem ") for line in bridge.read_text().splitlines()
                  if line.startswith("#audit_soroban_theorem "))
    if audit != THEOREMS:
        raise ValueError("the checked U256 host theorem list changed")
    shutil.copyfile(bridge, proof / f"{NAME}.lean")
    build_package(argparse.Namespace(name=NAME, aeneas_library=args.aeneas_library), proof)
    with (proof / "lakefile.toml").open("a") as lake:
        for package in ("NativeBudget", "NativeU256"):
            lake.write(f'\n[[lean_lib]]\nname = "{package}"\n')
    subprocess.run(["lake", "build"], cwd=proof, check=True)
    related = (kernel / "native-u256.json", refcell / "refcell-effects.json")
    return digest(reviewed), {str(path.relative_to(output)): digest(path) for path in related}


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty output directory: {output}")
    imports, parameters, entry = extract_host(output / "source", output, args)
    with (output / "aeneas-host.log").open("w") as log:
        direct = subprocess.run([args.aeneas.resolve(), "-backend", "lean", "-abort-on-error", "-dest",
                                 output / "direct", output / "host.llbc"],
                                stdout=log, stderr=subprocess.STDOUT, check=False)
    generated, related = assemble(output, args, parameters)
    report = {
        "scope": "reviewed-llbc-u256-add-host-conversion-metering-and-result",
        "host_revision": REVISION,
        "imports": imports,
        "source_sha256": SOURCES,
        "reviewed_bodies_sha256": REVIEWED,
        "instrumented_host_sha256": entry,
        "llbc_sha256": digest(output / "host.llbc"),
        "llbc_text_sha256": digest(output / "host.llbc.txt"),
        "charon_sha256": digest(args.charon.resolve()),
        "aeneas_direct_exit_status": direct.returncode,
        "parameters": parameters,
        "generated_lean_sha256": generated,
        "bridge_sha256": digest(EXAMPLE / "Bridge.lean"),
        "checked_theorems": THEOREMS,
        "supporting_reports_sha256": related,
        "assumptions": [
            "well-formed U256 values entering the host method after absolute handle conversion",
            "tracing and diagnostics disabled",
            "live Host referent and object borrows and vector append with the specified projected table semantics",
            "valid object indices below 2^31 and normal allocator execution",
            "host error payload conversion preserves its type and code",
        ],
    }
    report_path = output / "native-u256-host.json"
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    print(report_path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("host", "output", "ethnum-crate", "charon", "aeneas", "aeneas-library"):
        parser.add_argument(f"--{option}", type=Path, required=True)
    parser.add_argument("--rust-toolchain", default="nightly-2026-09-17")
    try:
        check(parser.parse_args())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native U256 Host audit failed: {error}\n")


if __name__ == "__main__":
    main()
