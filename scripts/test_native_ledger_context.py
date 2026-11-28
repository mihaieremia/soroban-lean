#!/usr/bin/env python3
"""Extract and prove Protocol 30 ledger version, sequence, timestamp and deadline getters."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
HOST = "soroban-env-host/src/host.rs"
ENTRY = "soroban-env-host/src/lib.rs"
NUM = "soroban-env-common/src/num.rs"
LEDGER_INFO = "soroban-env-host/src/ledger_info.rs"
LEDGER_HELPER = "soroban-env-host/src/host/ledger_info_helper.rs"
HOST_ERROR = "soroban-env-host/src/host/error.rs"
ERROR = "soroban-env-common/src/error.rs"
CONVERT = "soroban-env-common/src/convert.rs"
VMCALLER = "soroban-env-common/src/vmcaller_env.rs"
HOST_CONVERT = "soroban-env-host/src/host/conversion.rs"
GETTERS = (
    ("get_ledger_version", "native_ledger_version_entry", "x/2", "U32Val"),
    ("get_ledger_sequence", "native_ledger_sequence_entry", "x/3", "U32Val"),
    ("get_ledger_timestamp", "native_ledger_timestamp_entry", "x/4", "U64Val"),
    ("get_ledger_network_id", "native_ledger_network_id_entry", "x/6", "BytesObject"),
    ("get_max_live_until_ledger", "native_max_live_until_ledger_entry", "x/8", "U32Val"),
)
SOURCES = {
    HOST: "29dab11703256fe8fa58cf1f76556540325a8ca55beec6f75b75539d0d74f44e",
    ENTRY: "066328815dd01b7616d29bf56f74cf089c53cac95ae66910b44a56befe931cbb",
    NUM: "9242b8a3eeb918cbc602ecbb6e185b3d8bc6cacf27bb50d35c7aad767de5ff0c",
    "soroban-env-common/src/val.rs": "c236111a028b7dcde91dfc1e816ed22f5eabe94b95499d03fccf089a73b6ef8e",
    "soroban-env-common/src/wrapper_macros.rs": "0228b5e35382d4dbca4b760f3f6a57d0a7ecbb9ffa897f16d445c82ce6e63e93",
    "soroban-env-common/env.json": "1d923c53304031a6d77a5f1a555f6aca75f91a123eb1f82e53f8dbf0d2efe534",
    LEDGER_INFO: "5a7d202b945c0e639624746f926040eb873f640217652d55fb68fbc5acfb1f4c",
    LEDGER_HELPER: "9144a723b7119e868776cb21260b2f44ce286bc6a6485ada29c6133fc71e33ae",
    ERROR: "efd9f516f411d55dd01a22e33f3418068d82c715290382e98a5cba4f58bdc46e",
    CONVERT: "0ec5cb77ee4849bd270ce7ad629c793e921246f7f26e9c5d12bc6f412214b5ab",
    VMCALLER: "ea4fba3d54f89bdaacb93ba6132955f6b9fb4d78e4d07890adee5cdb6f6da1d8",
    HOST_CONVERT: "bccb03358f834c0558e7b077de23643c2a5cb2bbf13b427612c63c34a59a93f4",
    "soroban-env-host/src/host/metered_clone.rs": "e987eab2736380414d73d6d353743c42410751fac027630a9172fd6e812c1469",
    "soroban-env-common/src/bytes.rs": "768838872830e2352670e97ad9d9313c24db0efb8854847474739ed33c7c5735",
    "soroban-env-host/src/host/num.rs": "db5c486082fc7c58daba77fb9690801c6e68601b3db7a6a2de9ed04590327d3a",
    "soroban-env-host/src/host_object.rs": "f48df34cfd08f6a06c2b6a7e34e227524832648db1999792ff3f656d308e916e",
    HOST_ERROR: "6d4fa87584f3dc60588f83ac2bc359f8b89f6ca2b89b6bbfc34a32f854155faa",
}
INCLUDED = (
    "soroban_env_common::num", "soroban_env_common::val", "soroban_env_common::error",
    "soroban_env_common::bytes",
    "stellar_xdr::generated::sc_error_type", "stellar_xdr::generated::sc_error_code",
    "stellar_xdr::generated::sc_bytes", "stellar_xdr::generated::BytesM",
    "stellar_xdr::generated::_::try_from",
)
OPAQUE = (
    "crate::host::Host", "crate::host::error::DebugInfo",
    "crate::host::_::try_borrow_ledger", "crate::host::error::_::err",
    "crate::host::timestamp_extraction::_::obj_from_u64",
    "crate::host::_::native_allocate_ledger_bytes",
    "crate::host::conversion::_::native_charge_ledger_bytes_copy",
)
METHODS = {
    **{f"host.Host.native_{method}": HOST for method, _, _, result_type in GETTERS
       if result_type != "U64Val"},
    "host.timestamp_extraction.Host.native_get_ledger_timestamp": HOST,
    **{root: ENTRY for _, root, _, _ in GETTERS},
    "host.Host.get_ledger_protocol_version": HOST,
    "host.Host.with_ledger_info": HOST,
    "host.ledger_info_helper.Host.max_live_until_ledger": LEDGER_HELPER,
    "ledger_info.LedgerInfo.max_live_until_ledger_checked": LEDGER_INFO,
    "soroban_env_common.num.U32Val.Insts.CoreConvertFromU32.from": NUM,
    "soroban_env_common.num.is_small_u64": NUM,
    "soroban_env_common.num.U64Small.Insts.CoreConvertTryFromU64ConversionError.try_from": NUM,
    "soroban_env_common.num.U64Val.Insts.Soroban_env_hostHostTimestamp_extractionTimestampTryFromVal.try_from_val": HOST,
    "soroban_env_common.error.Error.from_type_and_code": ERROR,
    "host.error.HostError.Insts.CoreConvertFrom.from": HOST_ERROR,
    "host.error.HostError.Insts.CoreConvertIntoError.into": HOST_ERROR,
    "host.conversion.Host.scbytes_from_slice": HOST_CONVERT,
    "host.conversion.Host.scbytes_from_vec": HOST_CONVERT,
    "host.conversion.Host.metered_slice_to_vec": HOST_CONVERT,
}
EXTERNAL_FUNCTIONS = {
    "core.cell.Ref.Insts.CoreOpsDerefDeref.deref", "core.option.Option.as_ref",
    "core.option.Option.ok_or_else", "host.error.Host.err", "host.Host.try_borrow_ledger",
    "host.Host.Insts.Soroban_env_hostHostTimestamp_extractionObjectAllocation.obj_from_u64",
    "host.conversion.Host.native_charge_ledger_bytes_copy", "host.Host.native_allocate_ledger_bytes",
}
EXTERNAL_TYPES = {
    "core::cell::Ref",
    "core::io::error::Error", "core::str::error::Utf8Error",
    "soroban_env_host::host::error::DebugInfo", "soroban_env_host::host::Host",
}
THEOREMS = tuple(f"NativeLedgerContext.Bridge.{theorem}" for theorem in (
    "encode_u32", "encode_internal_error", "max_live_until_checked", "with_ledger_info_spec",
    "small_u64_threshold", "encode_inline_u64", "ledger_timestamp_matches",
    "ledger_version_matches", "ledger_sequence_matches", "max_live_until_matches",
    "version_guest_import", "sequence_guest_import", "max_live_until_guest_import",
    "timestamp_unavailable_guest_import", "timestamp_inline_guest_import", "timestamp_wide_guest_import",
    "ledger_network_id_matches", "network_id_bytes_size", "network_id_unavailable_guest_import",
    "network_id_guest_import",
))


def digest(data):
    return hashlib.sha256(data).hexdigest()


def archive(checkout, revision, directory):
    directory.mkdir(parents=True)
    with tempfile.TemporaryFile() as archive_file:
        subprocess.run(["git", "-C", str(checkout), "archive", revision],
                       stdout=archive_file, check=True)
        archive_file.seek(0)
        subprocess.run(["tar", "-xf", "-", "-C", str(directory)],
                       stdin=archive_file, check=True)
    for source, expected in SOURCES.items():
        if digest((directory / source).read_bytes()) != expected:
            raise ValueError(f"unexpected source hash: {revision}:{source}")


def specialize_timestamp_conversion(directory, getter):
    source = (directory / CONVERT).read_bytes()
    signature = (
        rb"^impl<E: Env> TryFromVal<E, u64> for U64Val \{\n"
        rb"    type Error = crate::Error;\n\n"
        rb"    fn try_from_val\(env: &E, v: &u64\) -> Result<Self, Self::Error> "
    )
    bodies = re.findall(signature + rb"(\{\n.*?^    \})", source, flags=re.MULTILINE | re.DOTALL)
    if len(bodies) != 1:
        raise ValueError("cannot isolate the pinned U64Val conversion body")
    body = bodies[0]
    # Aeneas does not lower the Into trait method as a higher-order argument.
    # Spell out map_err and ? in this single expression, preserving the Rust calls.
    wide_branch = b"Ok(env.obj_from_u64(v).map_err(Into::into)?.into())"
    if body.count(wide_branch) != 1:
        raise ValueError("cannot isolate the U64Val allocation expression")
    lowered_body = body.replace(wide_branch, b"""match env.obj_from_u64(v) {
                Ok(object) => Ok(object.into()),
                Err(error) => Err(error.into()),
            }""")
    module = b"""
mod timestamp_extraction {
    use super::{Host, HostError};
    use soroban_env_common::{Error, U64Object, U64Small, U64Val};

    trait ObjectAllocation {
        fn obj_from_u64(&self, value: u64) -> Result<U64Object, HostError>;
    }

    impl ObjectAllocation for Host {
        fn obj_from_u64(&self, value: u64) -> Result<U64Object, HostError> {
            self.add_host_object(value)
        }
    }

    trait TimestampTryFromVal: Sized {
        fn try_from_val(env: &Host, value: &u64) -> Result<Self, Error>;
    }

    impl TimestampTryFromVal for U64Val {
        fn try_from_val(env: &Host, v: &u64) -> Result<Self, Error> BODY
    }

    impl Host {
        GETTER
    }
}
"""
    return module.replace(b"BODY", lowered_body).replace(b"GETTER", getter), digest(body)


def specialize_network_id_effects(directory, getter):
    # Both shims forward to the same Rust operations at concrete types.
    allocator = b"self.add_host_object(self.scbytes_from_slice(li.network_id.as_slice())?)"
    if getter.count(allocator) != 1:
        raise ValueError("cannot isolate the network ID allocation call")
    getter = getter.replace(allocator, b"self.native_allocate_ledger_bytes(self.scbytes_from_slice(li.network_id.as_slice())?)")
    allocation_shim = b"""
    fn native_allocate_ledger_bytes(&self, bytes: ScBytes) -> Result<BytesObject, HostError> {
        self.add_host_object(bytes)
    }
"""
    conversion_path = directory / HOST_CONVERT
    conversion = conversion_path.read_bytes()
    charge = b"Vec::<u8>::charge_bulk_init_cpy(s.len() as u64, self)?;"
    if conversion.count(charge) != 1:
        raise ValueError("cannot isolate the byte copy charge")
    charge_shim = b"""
impl Host {
    fn native_charge_ledger_bytes_copy(&self, len: u64) -> Result<(), HostError> {
        Vec::<u8>::charge_bulk_init_cpy(len, self)
    }
}
"""
    conversion_path.write_bytes(conversion.replace(charge, b"self.native_charge_ledger_bytes_copy(s.len() as u64)?;")
                                + charge_shim)
    return getter + allocation_shim


def check_xdr_bytes(translation):
    names = {item["lean_name"]: item for item in (*translation["functions"], *translation["types"])}
    expected = {
        "BytesM.Insts.CoreConvertTryFromVecU8Error.try_from": (
            "generated.rs", "b13d3c32a853a0329805e3988be2e66ae1508cfc89670b70f8fa65f6e1f439a6"
        ),
        "sc_bytes.ScBytes": (
            "generated/sc_bytes.rs", "d73bfbbc5dc4b6ed33c86dae342a7dab1a8d97fee0c6ee36fa452dc12d7d6e2b"
        ),
    }
    cargo_home = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo")).resolve()
    checked = {}
    for name, (file, expected_hash) in expected.items():
        item = names.get(f"NativeLedgerContext.Code.stellar_xdr.generated.{name}")
        if not item or item.get("is_opaque") or not item.get("source"):
            raise ValueError(f"the native XDR item was not translated: {name}")
        path = Path(item["source"]["file"])
        pinned_path = f"stellar-xdr-30.0.0/src/{file}"
        if not path.as_posix().endswith(f"/{pinned_path}"):
            raise ValueError(f"unexpected source for {name}: {path}")
        if path.is_relative_to("/cargo/registry/src"):
            path = cargo_home / path.relative_to("/cargo")
        if digest(path.read_bytes()) != expected_hash:
            raise ValueError(f"unexpected pinned XDR source hash: {path}")
        checked[pinned_path] = expected_hash
    return checked


def add_extraction_roots(directory):
    source = (directory / HOST).read_bytes()
    methods = []
    roots = []
    body_hashes = {}
    timestamp_module = b""
    for method, root, _, result_type in GETTERS:
        name = method.encode()
        signature = rb"    fn " + name + (
            rb"\(\s*&self,\s*_vmcaller: &mut VmCaller<Host>,?\s*\) -> Result<"
        ) + result_type.encode() + rb", Self::Error> "
        bodies = re.findall(rb"^" + signature + rb"(\{\n.*?^    \})",
                            source, flags=re.MULTILINE | re.DOTALL)
        if len(bodies) != 1 or b"_vmcaller" in bodies[0]:
            raise ValueError(f"cannot isolate the source body of {name.decode()}")
        body = bodies[0]
        body_hashes[name.decode()] = digest(body)
        method_source = (b"pub(crate) fn native_" + name +
                         f"(&self) -> Result<{result_type}, HostError> ".encode() + body)
        if method == "get_ledger_timestamp":
            timestamp_module, conversion_hash = specialize_timestamp_conversion(directory, method_source)
        elif method == "get_ledger_network_id":
            methods.append(b"    " + specialize_network_id_effects(directory, method_source))
        else:
            methods.append(b"    " + method_source)
        roots.append(f"pub fn {root}(env: &Host) -> Result<{result_type}, HostError> {{\n"
                     f"    env.native_{method}()\n}}".encode())
    # The unused VmCaller parameter pulls Wasmi's caller state into Charon.
    # Move each body verbatim to an inherent method kept in the same Rust module.
    with (directory / HOST).open("ab") as host:
        host.write(b"\nimpl Host {\n" + b"\n\n".join(methods) + b"\n}\n" + timestamp_module)
    with (directory / ENTRY).open("ab") as entry:
        entry.write(b"\n" + b"\n\n".join(roots) + b"\n")
    return body_hashes, conversion_hash


def check(args):
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_text())
    revision = inventory["host_revision"]
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty output directory: {output}")
    native = output / "source"
    archive(args.host, revision, native)
    body_hashes, conversion_hash = add_extraction_roots(native)
    extraction = output / "proof"
    example = ROOT / "examples/native-ledger-context"
    command = [
        sys.executable, str(ROOT / "scripts/extract.py"),
        "--manifest", str(native / "Cargo.toml"), "--output", str(extraction),
        "--name", "NativeLedgerContext", "--cargo-arg=-p",
        "--cargo-arg=soroban-env-host", "--cargo-arg=--lib", "--cargo-arg=--locked",
        "--bridge", str(example / "Bridge.lean"), "--external-models", str(example / "SourceModels"),
        "--scope-lean-discriminants", "--check",
    ]
    roots = tuple(f"crate::{root}" for _, root, _, _ in GETTERS)
    for flag, names in (("--root", roots), ("--opaque", OPAQUE), ("--include-rust", INCLUDED),
                        ("--theorem", THEOREMS)):
        for name in names:
            command.extend((flag, name))
    for flag in ("charon", "aeneas", "aeneas_library"):
        value = getattr(args, flag)
        if value is not None:
            command.extend((f"--{flag.replace('_', '-')}", str(value.resolve())))
    subprocess.run(command, check=True, env={**os.environ, "GIT_REVISION": revision})

    evidence = json.loads((extraction / "extraction.json").read_text())
    translation = json.loads((extraction / "translation.json").read_text())
    if evidence["checked_theorems"] != list(THEOREMS) or not evidence["lean_build_checked"]:
        raise ValueError("extraction did not audit the requested ledger getter theorems")
    if translation["crate"] != "soroban_env_host":
        raise ValueError("extraction used an unexpected Rust crate")
    translated = {item["lean_name"]: item for item in translation["functions"]}
    for method, source in METHODS.items():
        item = translated.get(f"NativeLedgerContext.Code.{method}")
        if not item or item["is_opaque"] or item["source"]["file"] != source:
            raise ValueError(f"the native body was not translated: {method}")
        if item["is_local"] and evidence["translated_local_sources_sha256"].get(source) != digest(
            (native / source).read_bytes()
        ):
            raise ValueError(f"unexpected translated source hash: {source}")
    external_functions = {item["lean_name"] for item in translation["functions"] if item["is_opaque"]}
    external_types = {item["rust_name"] for item in translation["types"]
                      if item["lean_file"] == "NativeLedgerContext/Code/TypesExternal_Template.lean"}
    if external_functions != EXTERNAL_FUNCTIONS or external_types != EXTERNAL_TYPES:
        raise ValueError("the extraction dependencies differ from the ledger proof boundary")
    xdr_sources = check_xdr_bytes(translation)

    report = {
        "scope": "pinned-rust-getter-bodies-and-guest-results",
        "protocol": inventory["protocol"],
        "host_revision": revision,
        "pinned_sources_sha256": SOURCES,
        "pinned_xdr_sources_sha256": xdr_sources,
        "getter_body_sha256": body_hashes,
        "timestamp_conversion_body_sha256": conversion_hash,
        "timestamp_conversion_lowering": (
            "Specialize TryFromVal to Host with a scoped object allocation trait. "
            "Replace the map_err and ? expression with an explicit match."
        ),
        "wrapper_change": "Move getter bodies into inherent methods without the unused VmCaller.",
        "network_id_lowering": "Specialize byte-copy charging and BytesObject allocation through forwarding shims.",
        "guest_imports": [guest_import for _, _, guest_import, _ in GETTERS],
        "external_interfaces": ["shared ledger borrow", "diagnostic error construction", "U64 object allocation",
                                "byte-copy charging", "BytesObject allocation"],
        "external_functions": sorted(external_functions),
        "external_types": sorted(external_types),
        "external_models_sha256": evidence["external_models_sha256"],
        "lean_discriminants": evidence["lean_discriminants"],
        "unmodeled_dispatch": ["tracing", "fuel settlement", "dispatch budget charge"],
        "timestamp_guest_success_boundary": (
            "Wide values assume successful native allocation and capacity for both absolute "
            "and relative handles. The relative handle is checked against the modeled guest table."
        ),
        "checked_theorems": evidence["checked_theorems"],
        "extraction_report": "proof/extraction.json",
    }
    report_path = output / "native-ledger-context.json"
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    print(report_path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--host", type=Path, required=True, help="checkout with the pinned host commit")
    parser.add_argument("--output", type=Path, required=True, help="empty evidence directory")
    parser.add_argument("--charon", type=Path)
    parser.add_argument("--aeneas", type=Path)
    parser.add_argument("--aeneas-library", type=Path, help="local Aeneas backends/lean checkout")
    try:
        check(parser.parse_args())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native ledger context extraction failed: {error}\n")


if __name__ == "__main__":
    main()
