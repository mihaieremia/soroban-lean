#!/usr/bin/env python3
"""Prove selected Val ABI operations extracted from pinned Soroban Rust source."""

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
    f"{COMMON}/num.rs": "9242b8a3eeb918cbc602ecbb6e185b3d8bc6cacf27bb50d35c7aad767de5ff0c",
    f"{COMMON}/val.rs": "c236111a028b7dcde91dfc1e816ed22f5eabe94b95499d03fccf089a73b6ef8e",
}
METHODS = {
    "num.Val.from_u32": ("num.rs", "u32", "encode_u32"),
    "num.Val.from_i32": ("num.rs", "i32", "encode_i32"),
    "val.Val.from_bool": ("val.rs", "bool", "encode_bool"),
    "val.Val.from_void": ("val.rs", "void", "encode_void"),
    "val.Val.get_major": ("val.rs", "major", "major_matches"),
    "val.Val.get_minor": ("val.rs", "minor", "minor_matches"),
    "val.Val.get_body": ("val.rs", "body", "body_matches"),
    "val.Val.get_signed_body": ("val.rs", "signed_body", "signed_body_matches"),
    "val.Val.get_tag_u8": ("val.rs", None, "raw_tag_matches"),
    "val.Val.is_object": ("val.rs", "is_object", "object_tag_matches"),
    "val.Val.is_true": ("val.rs", "is_true", "true_matches"),
    "val.Val.is_false": ("val.rs", "is_false", "false_matches"),
    "val.Val.is_void": ("val.rs", "is_void", "void_matches"),
    "val.Val.has_tag": ("val.rs", "has_u32_tag", "u32_tag_matches"),
}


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
    for source, expected in SOURCES.items():
        if digest(directory / source) != expected:
            raise ValueError(f"unexpected file hash for {revision}:{source}")

    with (directory / ENTRY).open("ab") as entry:
        entry.write(b"\n" + (EXAMPLE / "entry.rs").read_bytes())


def check(args):
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_text())
    revision = inventory["host_revision"]
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty output directory: {output}")

    native = output / "source"
    archive_host(args.host, revision, native)
    proof = output / "proof"
    command = [
        sys.executable, str(ROOT / "scripts/extract.py"),
        "--manifest", str(native / "Cargo.toml"),
        "--output", str(proof), "--name", "NativeValAbi",
        "--cargo-arg=-p", "--cargo-arg=soroban-env-common", "--cargo-arg=--lib",
        "--cargo-arg=--locked", "--qualify-lean-bool",
        "--bridge", str(EXAMPLE / "Bridge.lean"), "--check",
    ]
    roots = [root for _, root, _ in METHODS.values() if root is not None]
    roots.append("has_i32_tag")
    theorems = [f"NativeValAbi.Bridge.{theorem}" for _, _, theorem in METHODS.values()]
    theorems.append("NativeValAbi.Bridge.i32_tag_matches")
    for root in roots:
        command.extend(("--root", f"crate::abi_{root}"))
    for theorem in theorems:
        command.extend(("--theorem", theorem))
    for flag in ("charon", "aeneas", "aeneas_library"):
        value = getattr(args, flag)
        if value is not None:
            command.extend((f"--{flag.replace('_', '-')}", str(value.resolve())))
    subprocess.run(command, check=True, env={**os.environ, "GIT_REVISION": revision})

    evidence = json.loads((proof / "extraction.json").read_text())
    if evidence["checked_theorems"] != theorems:
        raise ValueError("extraction did not audit every requested Val ABI theorem")
    if evidence["opaque_items"] or evidence["external_models_sha256"]:
        raise ValueError("extraction used custom replacements for Rust items")
    hashes = evidence["translated_local_sources_sha256"]
    for source, expected in SOURCES.items():
        if hashes.get(source) != expected:
            raise ValueError(f"extraction did not use pinned native source {source}")

    translation = json.loads((proof / "translation.json").read_text())
    translated = {
        function["lean_name"]: function["source"]["file"]
        for function in translation["functions"]
        if function.get("is_local") and not function.get("is_opaque") and function.get("source")
    }
    methods = {f"NativeValAbi.Code.{method}": f"{COMMON}/{file}"
               for method, (file, _, _) in METHODS.items()}
    if translation["crate"] != "soroban_env_common" or any(
        translated.get(method) != source for method, source in methods.items()
    ):
        raise ValueError("the original Val ABI methods were not translated")

    report = {
        "scope": "pinned-rust-native-method-model",
        "protocol": inventory["protocol"],
        "host_revision": revision,
        "upstream_source_sha256": SOURCES,
        "extraction_entry": ENTRY,
        "extraction_entry_sha256": digest(native / ENTRY),
        "checked_theorems": theorems,
        "lean_bool_qualification": evidence["lean_bool_qualification"],
        "translated_methods": methods,
        "extraction_report": "proof/extraction.json",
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
