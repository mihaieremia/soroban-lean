#!/usr/bin/env python3
"""Extract and prove the pinned Stellar host's checked ledger deadlines."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


from test_native_budget import PROTOCOL_28_REVISION


ROOT = Path(__file__).resolve().parents[1]
SOURCE = "soroban-env-host/src/ledger_info.rs"
SOURCE_SHA256 = "5a7d202b945c0e639624746f926040eb873f640217652d55fb68fbc5acfb1f4c"
METHODS = {
    f"NativeLedgerTtl.Code.ledger_info.LedgerInfo.{bound}_live_until_ledger_checked":
        f"NativeLedgerTtl.Bridge.{bound}_live_until_matches_host"
    for bound in ("max", "min")
}
ENTRY = "soroban-env-host/src/lib.rs"
WRAPPER = b"""
pub fn native_ttl_entry(ledger: &ledger_info::LedgerInfo) -> Option<u32> {
    ledger.max_live_until_ledger_checked()
}

pub fn native_min_ttl_entry(ledger: &ledger_info::LedgerInfo, persistent: bool) -> Option<u32> {
    let durability = if persistent {
        xdr::ContractDataDurability::Persistent
    } else {
        xdr::ContractDataDurability::Temporary
    };
    ledger.min_live_until_ledger_checked(durability)
}
"""


def digest(data):
    return hashlib.sha256(data).hexdigest()


def archive_host(checkout, revision, directory):
    directory.mkdir(parents=True)
    with tempfile.TemporaryFile() as archive:
        subprocess.run(
            ["git", "-C", str(checkout), "archive", "--format=tar", revision],
            stdout=archive, check=True,
        )
        archive.seek(0)
        subprocess.run(["tar", "-xf", "-", "-C", str(directory)], stdin=archive, check=True)
    if digest((directory / SOURCE).read_bytes()) != SOURCE_SHA256:
        raise ValueError(f"unexpected file hash for {revision}:{SOURCE}")

    # Charon's root filter cannot select an inherent Rust impl directly.
    with (directory / ENTRY).open("ab") as entry:
        entry.write(b"\n" + WRAPPER)


def check(args):
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_text())
    revision = PROTOCOL_28_REVISION if args.protocol == 28 else inventory["host_revision"]
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty output directory: {output}")

    native = output / "source"
    archive_host(args.host, revision, native)
    extraction = output / "proof"
    command = [
        sys.executable, str(ROOT / "scripts/extract.py"),
        "--manifest", str(native / "Cargo.toml"),
        "--output", str(extraction),
        "--name", "NativeLedgerTtl", "--scope-lean-discriminants",
        "--root", "crate::native_ttl_entry", "--root", "crate::native_min_ttl_entry",
        "--cargo-arg=-p", "--cargo-arg=soroban-env-host", "--cargo-arg=--lib",
        "--cargo-arg=--locked",
        "--bridge", str(ROOT / "examples/native-ledger-ttl/Bridge.lean"),
        "--check",
    ]
    for theorem in METHODS.values():
        command.extend(("--theorem", theorem))
    for flag in ("charon", "aeneas", "aeneas_library"):
        value = getattr(args, flag)
        if value is not None:
            command.extend((f"--{flag.replace('_', '-')}", str(value.resolve())))
    subprocess.run(command, check=True, env={**os.environ, "GIT_REVISION": revision})

    evidence = json.loads((extraction / "extraction.json").read_text())
    if not set(METHODS.values()) <= set(evidence["checked_theorems"]):
        raise ValueError("extraction did not audit both requested TTL theorems")
    if evidence["translated_local_sources_sha256"].get(SOURCE) != SOURCE_SHA256:
        raise ValueError("extraction did not use the pinned native source")
    if evidence["opaque_items"] or evidence["external_models_sha256"]:
        raise ValueError("extraction used custom replacements for Rust items")

    translation = json.loads((extraction / "translation.json").read_text())
    translated = {
        function["lean_name"] for function in translation["functions"]
        if function.get("is_local") and not function.get("is_opaque")
        and function.get("source", {}).get("file") == SOURCE
    }
    if translation["crate"] != "soroban_env_host" or not set(METHODS) <= translated:
        raise ValueError("the original native TTL methods were not translated")

    report = {
        "scope": "pinned-rust-native-method-model",
        "protocol": args.protocol,
        "host_revision": revision,
        "upstream_source": SOURCE,
        "upstream_source_sha256": SOURCE_SHA256,
        "extraction_entry": ENTRY,
        "extraction_entry_sha256": digest((native / ENTRY).read_bytes()),
        "checked_theorems": list(METHODS.values()),
        "translated_methods": list(METHODS),
        "extraction_report": "proof/extraction.json",
    }
    report_path = output / "native-ledger-ttl.json"
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    print(report_path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--protocol", type=int, choices=(28, 30), default=30)
    parser.add_argument("--host", type=Path, required=True, help="checkout with the pinned host commit")
    parser.add_argument("--output", type=Path, required=True, help="empty evidence directory")
    parser.add_argument("--charon", type=Path)
    parser.add_argument("--aeneas", type=Path)
    parser.add_argument("--aeneas-library", type=Path, help="local Aeneas backends/lean checkout")
    args = parser.parse_args()
    try:
        check(args)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native ledger TTL extraction failed: {error}\n")


if __name__ == "__main__":
    main()
