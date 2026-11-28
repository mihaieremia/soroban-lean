#!/usr/bin/env python3
"""Extract and prove Protocol 30 ledger version, sequence and deadline getter bodies."""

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
GETTERS = (
    ("get_ledger_version", "native_ledger_version_entry", "x/2"),
    ("get_ledger_sequence", "native_ledger_sequence_entry", "x/3"),
    ("get_max_live_until_ledger", "native_max_live_until_ledger_entry", "x/8"),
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
    HOST_ERROR: "6d4fa87584f3dc60588f83ac2bc359f8b89f6ca2b89b6bbfc34a32f854155faa",
}
INCLUDED = (
    "soroban_env_common::num", "soroban_env_common::val", "soroban_env_common::error",
    "stellar_xdr::generated::sc_error_type", "stellar_xdr::generated::sc_error_code",
)
OPAQUE = (
    "crate::host::Host", "crate::host::error::DebugInfo",
    "crate::host::_::try_borrow_ledger", "crate::host::error::_::err",
)
METHODS = {
    **{f"host.Host.native_{method}": HOST for method, _, _ in GETTERS},
    **{root: ENTRY for _, root, _ in GETTERS},
    "host.Host.get_ledger_protocol_version": HOST,
    "host.Host.with_ledger_info": HOST,
    "host.ledger_info_helper.Host.max_live_until_ledger": LEDGER_HELPER,
    "ledger_info.LedgerInfo.max_live_until_ledger_checked": LEDGER_INFO,
    "soroban_env_common.num.U32Val.Insts.CoreConvertFromU32.from": NUM,
    "soroban_env_common.error.Error.from_type_and_code": ERROR,
    "host.error.HostError.Insts.CoreConvertFrom.from": HOST_ERROR,
}
EXTERNAL_FUNCTIONS = {
    "core.cell.Ref.Insts.CoreOpsDerefDeref.deref", "core.option.Option.as_ref",
    "core.option.Option.ok_or_else", "host.error.Host.err", "host.Host.try_borrow_ledger",
}
EXTERNAL_TYPES = {
    "core::cell::Ref",
    "soroban_env_host::host::error::DebugInfo", "soroban_env_host::host::Host",
}
THEOREMS = tuple(f"NativeLedgerContext.Bridge.{theorem}" for theorem in (
    "encode_u32", "encode_internal_error", "max_live_until_checked", "with_ledger_info_spec",
    "ledger_version_matches", "ledger_sequence_matches", "max_live_until_matches",
    "version_guest_import", "sequence_guest_import", "max_live_until_guest_import",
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


def add_extraction_roots(directory):
    source = (directory / HOST).read_bytes()
    methods = []
    roots = []
    body_hashes = {}
    for method, root, _ in GETTERS:
        name = method.encode()
        signature = rb"    fn " + name + (
            rb"\(\s*&self,\s*_vmcaller: &mut VmCaller<Host>,?\s*\) -> Result<U32Val, Self::Error> "
        )
        bodies = re.findall(rb"^" + signature + rb"(\{\n.*?^    \})",
                            source, flags=re.MULTILINE | re.DOTALL)
        if len(bodies) != 1 or b"_vmcaller" in bodies[0]:
            raise ValueError(f"cannot isolate the source body of {name.decode()}")
        body = bodies[0]
        body_hashes[name.decode()] = digest(body)
        methods.append(b"    pub(crate) fn native_" + name +
                       b"(&self) -> Result<U32Val, HostError> " + body)
        roots.append(f"pub fn {root}(env: &Host) -> Result<U32Val, HostError> {{\n"
                     f"    env.native_{method}()\n}}".encode())
    # The unused VmCaller parameter pulls Wasmi's caller state into Charon.
    # Move each body verbatim to an inherent method kept in the same Rust module.
    with (directory / HOST).open("ab") as host:
        host.write(b"\nimpl Host {\n" + b"\n\n".join(methods) + b"\n}\n")
    with (directory / ENTRY).open("ab") as entry:
        entry.write(b"\n" + b"\n\n".join(roots) + b"\n")
    return body_hashes


def check(args):
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_text())
    revision = inventory["host_revision"]
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty output directory: {output}")
    native = output / "source"
    archive(args.host, revision, native)
    body_hashes = add_extraction_roots(native)
    extraction = output / "proof"
    example = ROOT / "examples/native-ledger-context"
    command = [
        sys.executable, str(ROOT / "scripts/extract.py"),
        "--manifest", str(native / "Cargo.toml"), "--output", str(extraction),
        "--name", "NativeLedgerContext", "--cargo-arg=-p",
        "--cargo-arg=soroban-env-host", "--cargo-arg=--lib", "--cargo-arg=--locked",
        "--bridge", str(example / "Bridge.lean"), "--external-models", str(example / "SourceModels"),
        "--check",
    ]
    roots = tuple(f"crate::{root}" for _, root, _ in GETTERS)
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

    report = {
        "scope": "pinned-rust-getter-bodies-and-guest-results",
        "protocol": inventory["protocol"],
        "host_revision": revision,
        "pinned_sources_sha256": SOURCES,
        "getter_body_sha256": body_hashes,
        "wrapper_change": "copy getter bodies verbatim into inherent methods without the unused VmCaller",
        "guest_imports": [guest_import for _, _, guest_import in GETTERS],
        "external_interfaces": ["shared ledger borrow", "diagnostic error construction"],
        "external_functions": sorted(external_functions),
        "external_types": sorted(external_types),
        "external_models_sha256": evidence["external_models_sha256"],
        "unmodeled_dispatch": ["tracing", "fuel settlement", "dispatch budget charge"],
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
