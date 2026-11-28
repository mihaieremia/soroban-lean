#!/usr/bin/env python3
"""Extract the pinned ledger dispatch wrappers for the tracing-disabled path."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from test_native_metered_ledger import DISPATCH_SHA256, DISPATCH_SOURCE, GETTERS, ROOT


NAME = "NativeHostDispatch"
REFILL = b"""                    let caller = vmcaller.try_mut().map_err(|e| Trap::from(HostError::from(e)))?;
                    FuelRefillable::add_fuel_to_vm(caller, &host).map_err(|he| Trap::from(he))?;
"""
REFILL_HELPER = b"""
#[inline(never)]
fn refill_ledger_dispatch(vmcaller: &mut VmCaller<Host>, host: &Host) -> Result<(), Trap> {
    let caller = vmcaller.try_mut().map_err(|e| Trap::from(HostError::from(e)))?;
    FuelRefillable::add_fuel_to_vm(caller, host).map_err(|he| Trap::from(he))
}
"""
OPAQUE = (
    "crate::host",
    "crate::budget",
    "crate::vm::fuel_refillable",
    "crate::vm::dispatch::refill_ledger_dispatch",
    "wasmi",
)
INCLUDE = ("crate::host::error::HostError", "soroban_wasmi::value::Value")


def without_tracing(source):
    if sha256(source).hexdigest() != DISPATCH_SHA256:
        raise ValueError("unexpected pinned Rust dispatch source")
    code, trace_blocks = re.subn(
        rb"(?m)^                    if host\.tracing_enabled\(\)\n"
        rb"                    \{\n[\s\S]*?^                    \}\n\n",
        b"", source,
    )
    if trace_blocks != 2 or code.count(REFILL) != 1:
        raise ValueError("unexpected structure of the pinned dispatch macro")
    code = code.replace(REFILL, b"                    refill_ledger_dispatch(&mut vmcaller, &host)?;\n")
    code = code.replace(b"enum TraceArg<T: Debug>", b"#[allow(dead_code)]\nenum TraceArg<T: Debug>")
    code = code.replace(b"macro_rules! homogenize_tuple", b"#[allow(unused_macros)]\nmacro_rules! homogenize_tuple")
    return code + REFILL_HELPER


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty output directory: {output}")

    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_text())
    revision = inventory["host_revision"]
    source = output / "source"
    source.mkdir(parents=True)
    with tempfile.TemporaryFile() as archive:
        subprocess.run([
            "git", "-C", str(args.host.resolve()), "archive", "--format=tar", revision,
        ], stdout=archive, check=True)
        archive.seek(0)
        subprocess.run(["tar", "-xf", "-", "-C", str(source)], stdin=archive, check=True)

    entry = source / DISPATCH_SOURCE
    projected = without_tracing(entry.read_bytes())
    entry.write_bytes(projected)
    projected_hash = sha256(projected).hexdigest()
    proof = output / "projection"
    command = [
        sys.executable, str(ROOT / "scripts/extract.py"), "--manifest", str(source / "Cargo.toml"),
        "--output", str(proof), "--name", NAME,
        "--cargo-arg=-p", "--cargo-arg=soroban-env-host", "--cargo-arg=--lib", "--cargo-arg=--locked",
    ]
    for getter in GETTERS:
        command.extend(("--root", f"crate::vm::dispatch::{getter}"))
    for name in OPAQUE:
        command.extend(("--opaque", name))
    for name in INCLUDE:
        command.extend(("--include-rust", name))
    for option in ("charon", "aeneas", "aeneas_library"):
        if (value := getattr(args, option)) is not None:
            command.extend((f"--{option.replace('_', '-')}", str(value.resolve())))
    subprocess.run(command, env={**os.environ, "GIT_REVISION": revision}, check=True)

    translation = json.loads((proof / "translation.json").read_text())
    evidence = json.loads((proof / "extraction.json").read_text())
    names = {
        f"{NAME}.Code.vm.dispatch.{getter}": f"soroban_env_host::vm::dispatch::{getter}"
        for getter in GETTERS
    }
    translated = {
        item["lean_name"]: item["rust_name"]
        for item in translation["functions"]
        if item["is_local"] and not item["is_opaque"]
        and item.get("source", {}).get("file") == DISPATCH_SOURCE
    }
    if not names.items() <= translated.items() or (
        evidence["translated_local_sources_sha256"].get(DISPATCH_SOURCE) != projected_hash
    ):
        raise ValueError("Aeneas did not translate the expected Rust dispatch arms")

    report = {
        "scope": "extracted-dispatch-projection",
        "host_revision": revision,
        "dispatch_source": DISPATCH_SOURCE,
        "upstream_sha256": DISPATCH_SHA256,
        "projected_sha256": projected_hash,
        "translated_methods": names,
        "projection": [
            "both tracing hooks disabled",
            "caller lookup and fuel refill moved into the opaque refill helper",
        ],
        "opaque_rust_items": list(OPAQUE),
        "lean_checked": False,
        "extraction_report": "projection/extraction.json",
    }
    destination = output / "native-dispatch-projection.json"
    destination.write_text(json.dumps(report, indent=2) + "\n")
    print(destination)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--host", type=Path, required=True, help="checkout with the pinned host commit")
    parser.add_argument("--output", type=Path, required=True, help="empty evidence directory")
    parser.add_argument("--charon", type=Path)
    parser.add_argument("--aeneas", type=Path)
    parser.add_argument("--aeneas-library", type=Path)
    try:
        check(parser.parse_args())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native dispatch extraction failed: {error}\n")


if __name__ == "__main__":
    main()
