#!/usr/bin/env python3
"""Prove Val and object-handle operations extracted from pinned Soroban Rust source."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / "examples/native-value-abi"
COMMON = "soroban-env-common/src"
ENTRY = f"{COMMON}/lib.rs"
SOURCES = {
    f"{COMMON}/env.rs": "d2b81cd30de3099dc714503c6d87904b38d76e5da23a70c33dc9a36e9ead3150",
    f"{COMMON}/num.rs": "9242b8a3eeb918cbc602ecbb6e185b3d8bc6cacf27bb50d35c7aad767de5ff0c",
    f"{COMMON}/error.rs": "efd9f516f411d55dd01a22e33f3418068d82c715290382e98a5cba4f58bdc46e",
    f"{COMMON}/object.rs": "8241f6640f0fb0f0fa875fce49490d0fe8247c682a6eeee37391f2d93a4ec8a7",
    f"{COMMON}/symbol.rs": "8c11e956065de27f8d67d55eab1fdfacc515d31c57c3e8e30baa5d905d30d68d",
    f"{COMMON}/val.rs": "c236111a028b7dcde91dfc1e816ed22f5eabe94b95499d03fccf089a73b6ef8e",
}
OBJECT_MODEL_SOURCES = {
    f"{COMMON}/wrapper_macros.rs": "0228b5e35382d4dbca4b760f3f6a57d0a7ecbb9ffa897f16d445c82ce6e63e93",
}
ENV_DEFAULT_ROOT = "crate::env::EnvBase::check_val_integrity"
OBJECT_CONVERSION_FILTER = "crate::object::{impl core::convert::TryFrom<_> for _}::try_from"
OBJECT_CONVERSION_RUST = (
    "soroban_env_common::object::{impl core::convert::TryFrom<soroban_env_common::val::Val, "
    "soroban_env_common::val::ConversionError> for soroban_env_common::object::Object}::try_from"
)
METHODS = {
    "num.Val.from_u32": ("num.rs", "u32", "encode_u32"),
    "num.Val.from_i32": ("num.rs", "i32", "encode_i32"),
    "val.Val.from_bool": ("val.rs", "bool", "encode_bool"),
    "val.Val.from_void": ("val.rs", "void", "encode_void"),
    "val.Val.get_major": ("val.rs", "major", "major_matches"),
    "val.Val.get_minor": ("val.rs", "minor", "minor_matches"),
    "val.Val.get_body": ("val.rs", "body", "body_matches"),
    "val.Val.get_signed_body": ("val.rs", "signed_body", "signed_body_matches"),
    "val.Val.is_good": ("val.rs", "good", "integrity_matches"),
    "env.EnvBase.check_val_integrity.default": ("env.rs", None, "default_integrity_matches"),
    "val.Val.get_tag_u8": ("val.rs", None, "raw_tag_matches"),
    "val.Val.is_object": ("val.rs", "is_object", "object_tag_matches"),
    "val.Val.is_true": ("val.rs", "is_true", "true_matches"),
    "val.Val.is_false": ("val.rs", "is_false", "false_matches"),
    "val.Val.is_void": ("val.rs", "is_void", "void_matches"),
    "val.Val.has_tag": ("val.rs", "has_u32_tag", "u32_tag_matches"),
}

XDR_DIRECTORY = "stellar-xdr-30.0.0/src/generated"
XDR_SOURCES = {
    "sc_error_type": ("ScErrorType", "91693bd388dcb8647f7c15b2005f4b002e918b2401869c44f3ca7dc4a7c03588"),
    "sc_error_code": ("ScErrorCode", "18c4a7e43d080464a9c2f87726af3a466a1e43f92fc3bf9a1a2027bc76ed4e0e"),
}

HANDLE_SOURCE = "soroban-env-host/src/host_object.rs"
HANDLE_SOURCES = {HANDLE_SOURCE: "f48df34cfd08f6a06c2b6a7e34e227524832648db1999792ff3f656d308e916e"}
HANDLE_METHODS = ("is_relative_object_handle", "handle_to_index")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def archive_host(checkout, revision, directory):
    directory.mkdir(parents=True)
    with tempfile.TemporaryFile() as archive:
        subprocess.run(
            ["git", "-C", str(checkout), "archive", "--format=tar", revision],
            stdout=archive, check=True,
        )
        archive.seek(0)
        subprocess.run(["tar", "-xf", "-", "-C", str(directory)], stdin=archive, check=True)
    for source, expected in (SOURCES | OBJECT_MODEL_SOURCES | HANDLE_SOURCES).items():
        if digest(directory / source) != expected:
            raise ValueError(f"unexpected file hash for {revision}:{source}")

    with (directory / ENTRY).open("ab") as entry:
        entry.write(b"\n" + (EXAMPLE / "entry.rs").read_bytes())


def extract_methods(args, native, output, revision, *, name, crate, bridge, roots,
                    methods, theorems, sources, options=(), models=None, opaque_items=()):
    command = [
        sys.executable, str(ROOT / "scripts/extract.py"),
        "--manifest", str(native / "Cargo.toml"),
        "--output", str(output), "--name", name,
        "--cargo-arg=-p", f"--cargo-arg={crate.replace('_', '-')}", "--cargo-arg=--lib",
        "--cargo-arg=--locked", "--bridge", str(bridge), "--check", *options,
    ]
    if models is not None:
        command.extend(("--external-models", str(models)))
    for item in opaque_items:
        command.extend(("--opaque", item))
    for root in roots:
        command.extend(("--root", root))
    for theorem in theorems:
        command.extend(("--theorem", theorem))
    for flag in ("charon", "aeneas", "aeneas_library"):
        value = getattr(args, flag)
        if value is not None:
            command.extend((f"--{flag.replace('_', '-')}", str(value.resolve())))
    subprocess.run(command, check=True, env={**os.environ, "GIT_REVISION": revision})

    evidence = json.loads((output / "extraction.json").read_text())
    if evidence["checked_theorems"] != theorems:
        raise ValueError(f"extraction did not audit every requested theorem for {name}")
    if evidence["opaque_items"] != list(opaque_items):
        raise ValueError(f"unexpected explicit opaque Rust items for {name}")
    expected_models = {f"{name}/Code/{file.name}": digest(file) for file in models.glob("*.lean")} if models else {}
    if evidence["external_models_sha256"] != expected_models:
        raise ValueError(f"unexpected external models for {name}")
    hashes = evidence["translated_local_sources_sha256"]
    for source, expected in sources.items():
        if hashes.get(source) != expected:
            raise ValueError(f"extraction did not use pinned native source {source}")

    translation = json.loads((output / "translation.json").read_text())
    translated = {
        function["lean_name"]: function["source"]["file"]
        for function in translation["functions"]
        if function.get("is_local") and not function.get("is_opaque") and function.get("source")
    }
    if translation["crate"] != crate or any(
        translated.get(method) != source for method, source in methods.items()
    ):
        raise ValueError(f"the original Rust methods for {name} were not translated")
    return evidence, translation


def check_xdr_translation(translation):
    functions = {item["lean_name"]: item for item in translation["functions"]}
    opaque = {item["rust_name"] for item in functions.values() if item["is_opaque"]}
    if opaque != {"core::intrinsics::transmute", OBJECT_CONVERSION_RUST}:
        raise ValueError("unexpected opaque Rust function in the value ABI extraction")
    object_conversion = functions["object.Object.Insts.CoreConvertTryFromValConversionError.try_from"]
    if object_conversion["source"]["file"] != f"{COMMON}/object.rs":
        raise ValueError("the object conversion model is not linked to the pinned Rust wrapper")
    cargo_home = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo")).resolve()
    checked = {}
    for module, (type_name, expected) in XDR_SOURCES.items():
        method = (
            f"NativeValAbi.Code.stellar_xdr.generated.{module}.{type_name}."
            "Insts.CoreConvertTryFromI32Error.try_from"
        )
        entry = functions.get(method)
        if entry is None or entry["is_opaque"]:
            raise ValueError(f"the XDR conversion {method} was not translated")
        source = Path(entry["source"]["file"])
        suffix = f"/{XDR_DIRECTORY}/{module}.rs"
        if not source.as_posix().endswith(suffix):
            raise ValueError(f"unexpected source for {method}: {source}")
        if source.is_relative_to("/cargo/registry/src"):
            source = cargo_home / source.relative_to("/cargo")
        if digest(source) != expected:
            raise ValueError(f"unexpected pinned XDR source hash: {source}")
        checked[method] = {"source": suffix.lstrip("/"), "sha256": expected}
    return checked


def check(args):
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_text())
    revision = inventory["host_revision"]
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty output directory: {output}")

    native = output / "source"
    archive_host(args.host, revision, native)
    roots = [f"crate::abi_{root}" for _, root, _ in METHODS.values() if root is not None]
    roots.extend(("crate::abi_has_i32_tag", ENV_DEFAULT_ROOT))
    theorems = [f"NativeValAbi.Bridge.{theorem}" for _, _, theorem in METHODS.values()]
    theorems.extend(("NativeValAbi.Bridge.i32_tag_matches", "NativeValAbi.Bridge.xdr_code_valid"))
    methods = {f"NativeValAbi.Code.{method}": f"{COMMON}/{file}"
               for method, (file, _, _) in METHODS.items()}
    methods["NativeValAbi.Code.stellar_xdr.generated.sc_error.ScError."
            "Insts.CoreConvertTryFromErrorError.try_from"] = f"{COMMON}/error.rs"
    methods["NativeValAbi.Code.error.Error.from_type_and_code"] = f"{COMMON}/error.rs"
    evidence, translation = extract_methods(
        args, native, output / "proof", revision,
        name="NativeValAbi", crate="soroban_env_common", bridge=EXAMPLE / "Bridge.lean",
        roots=roots, methods=methods, theorems=theorems, sources=SOURCES,
        models=EXAMPLE / "SourceModels", opaque_items=(OBJECT_CONVERSION_FILTER,),
        options=(
            "--scope-lean-discriminants", "--qualify-lean-bool", "--qualify-lean-reference", "val.Val.get_major",
            "--qualify-lean-reference", "val.Val.is_good",
            "--include-rust", "stellar_xdr::generated::sc_error_type",
            "--include-rust", "stellar_xdr::generated::sc_error_code",
        ),
    )

    handle_methods = {f"NativeHandle.Code.host_object.{method}": HANDLE_SOURCE
                      for method in HANDLE_METHODS}
    handle_theorems = [f"NativeHandle.Bridge.{theorem}" for theorem in
                       ("relative_matches", "index_matches", "guest_reference_matches")]
    extract_methods(
        args, native, output / "object-handle", revision,
        name="NativeHandle", crate="soroban_env_host",
        bridge=ROOT / "examples/native-object-handle/Bridge.lean",
        roots=[f"crate::host_object::{method}" for method in HANDLE_METHODS],
        methods=handle_methods, theorems=handle_theorems, sources=HANDLE_SOURCES,
    )

    report = {
        "scope": "pinned-rust-native-method-model",
        "protocol": inventory["protocol"],
        "host_revision": revision,
        "upstream_source_sha256": SOURCES,
        "extraction_entry": ENTRY,
        "extraction_entry_sha256": digest(native / ENTRY),
        "checked_theorems": theorems,
        "lean_discriminants": evidence["lean_discriminants"],
        "lean_bool_qualification": evidence["lean_bool_qualification"],
        "lean_reference_qualification": evidence["lean_reference_qualification"],
        "external_models_sha256": evidence["external_models_sha256"],
        "translated_xdr_methods": check_xdr_translation(translation),
        "object_conversion_model": {
            "rust_function": OBJECT_CONVERSION_RUST,
            "macro_source_sha256": OBJECT_MODEL_SOURCES,
        },
        "translated_methods": methods,
        "extraction_report": "proof/extraction.json",
        "object_handle": {
            "upstream_source_sha256": HANDLE_SOURCES,
            "checked_theorems": handle_theorems,
            "translated_methods": handle_methods,
            "extraction_report": "object-handle/extraction.json",
        },
    }
    report_path = output / "native-value-abi.json"
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    print(report_path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--host", type=Path, required=True, help="checkout with the pinned host commit")
    parser.add_argument("--output", type=Path, required=True, help="empty evidence directory")
    parser.add_argument("--charon", type=Path)
    parser.add_argument("--aeneas", type=Path)
    parser.add_argument("--aeneas-library", type=Path, help="local Aeneas backends/lean checkout")
    args = parser.parse_args()
    try:
        check(args)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native Val ABI extraction failed: {error}\n")


if __name__ == "__main__":
    main()
