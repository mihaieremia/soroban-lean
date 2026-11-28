#!/usr/bin/env python3
"""Extract the pinned VmCaller borrow and check writeback into its Option."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import tomllib

from extract_native_dispatch import DISPATCH_SHA256, DISPATCH_SOURCE, REFILL, ROOT
from test_native_ledger_context import SOURCES as LEDGER_SOURCES, VMCALLER
from test_native_wasmi_dispatch import read_source, require
from test_native_wasmi_integer import ENGINE_SHA256, digest, verify_lock


NAME = "NativeVmCaller"
EXAMPLE = ROOT / "examples/native-vmcaller"
ENTRY = "soroban-env-common/src/lib.rs"
ERROR = "soroban-env-common/src/error.rs"
VAL = "soroban-env-common/src/val.rs"
WRAPPERS = "soroban-env-common/src/wrapper_macros.rs"
FUEL = "soroban-env-host/src/vm/fuel_refillable.rs"
CALLER = "src/func/caller.rs"
PINNED_SOURCES = {
    **{path: LEDGER_SOURCES[path] for path in (VMCALLER, ERROR, VAL, WRAPPERS)},
    ENTRY: "57665754a7a74c76b2f6c90a6f846e45d917eec2b48427f7c606fb8049cf74d2",
    DISPATCH_SOURCE: DISPATCH_SHA256,
    FUEL: "b8e65b7971534028a2e4f2e865653cee23252a4b750ba5c9da35071b7b1cb110",
}
XDR_VERSION = "30.0.0"
XDR_SHA256 = "56f2fb2008b42fc746c0f6b46e375600068dd91f07748e9f1737c6341a2255f2"
THEOREMS = tuple(f"{NAME}.Bridge.{name}" for name in (
    "context_type_code", "encode_context_internal", "replace_some", "replace_none",
    "refill_some", "refill_none", "refill_writeback", "absent_refill_writeback",
))
ROOTS = ("replace", "refill")
PREFIX = "soroban_env_common::native_vmcaller_proof"
WASMI_CALLER = "soroban_wasmi::func::caller::Caller"
WASMI_ADD_FUEL = f"soroban_wasmi::func::caller::{{{WASMI_CALLER}<'a, T>}}::add_fuel"

PROJECTION = """
#[cfg(feature = "wasmi")]
#[allow(dead_code)]
mod native_vmcaller_proof {
    use crate::{Error, VmCaller, xdr::{ScErrorCode, ScErrorType}};

    pub fn replace<'a, T>(
        vmcaller: &mut VmCaller<'a, T>, replacement: wasmi::Caller<'a, T>, status: Result<(), Error>,
    ) -> Result<(), Error> REPLACE_BODY

    pub fn refill<'a, T>(
        vmcaller: &mut VmCaller<'a, T>, amount: u64,
    ) -> Result<Result<(), wasmi::errors::FuelError>, Error> REFILL_BODY
}
"""


def source_archive(host, revision, destination):
    destination.mkdir(parents=True)
    with tempfile.TemporaryFile() as archive:
        subprocess.run(["git", "-C", str(host), "archive", revision], stdout=archive, check=True)
        archive.seek(0)
        subprocess.run(["tar", "-xf", "-", "-C", str(destination)], stdin=archive, check=True)
    for path, expected in PINNED_SOURCES.items():
        if digest((destination / path).read_bytes()) != expected:
            raise ValueError(f"unexpected pinned source hash: {revision}:{path}")


def specialize(original):
    methods = re.findall(
        r"(?ms)^    pub fn try_mut\(&mut self\) -> Result<&mut wasmi::Caller<'a, T>, Error> (\{.*?^    \})",
        original,
    )
    if len(methods) != 1:
        raise ValueError("cannot identify the pinned VmCaller.try_mut")
    body = methods[0]
    match = "&mut self.0"
    selected = "Some(caller) => Ok(caller),"
    if body.count(match) != 1 or body.count(selected) != 1:
        raise ValueError("the pinned mutably borrowed caller arm changed")

    # The pinned Aeneas backend cannot return the mutable reference inside
    # Result. Consume it within the Some arm and retain the original None
    # branch and error constructor.
    focused = body.replace(match, "&mut vmcaller.0")
    projected = PROJECTION.replace("REPLACE_BODY", focused.replace(
        selected, "Some(caller) => { *caller = replacement; status },",
    )).replace("REFILL_BODY", focused.replace(
        selected, "Some(caller) => Ok(caller.add_fuel(amount)),",
    ))
    return projected.encode(), body


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty evidence directory: {output}")
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_text())
    revision = inventory["host_revision"]
    lock = verify_lock(args.host, inventory)
    xdr = [(p["version"], p.get("checksum")) for p in tomllib.loads(lock.decode())["package"]
           if p["name"] == "stellar-xdr"]
    if xdr != [(XDR_VERSION, XDR_SHA256)]:
        raise ValueError("stellar-xdr dependency pin changed")

    source = output / "source"
    source_archive(args.host.resolve(), revision, source)
    engine_name = f"soroban-wasmi-{inventory['wasmi']}"
    caller, caller_hash = read_source(args.engine, engine_name, CALLER, ENGINE_SHA256)
    excerpts = []
    require(caller, CALLER, """
        pub fn add_fuel(&mut self, delta: u64) -> Result<(), FuelError> {
            self.ctx.store.add_fuel(delta)
        }
    """, excerpts)
    require((source / DISPATCH_SOURCE).read_text(), DISPATCH_SOURCE,
            "let mut vmcaller = VmCaller(Some(caller));", excerpts)
    require((source / DISPATCH_SOURCE).read_text(), DISPATCH_SOURCE, REFILL.decode(), excerpts)
    require((source / FUEL).read_text(), FUEL, """
        fn add_fuel_to_vm(&mut self, host: &Host) -> Result<(), HostError> {
            if !self.is_clean()? {
                return Err(host.err(
                    ScErrorType::WasmVm,
                    ScErrorCode::InternalError,
                    "VM fuel must be clean before we supply to it",
                    &[],
                ));
            }
            let fuel = host.as_budget().get_wasmi_fuel_remaining()?;
            self.add_fuel(fuel)
        }
    """, excerpts)
    require((source / FUEL).read_text(), FUEL, "impl_refillable_for_store!(Caller<'a, Host>);", excerpts)

    projected, borrow_body = specialize((source / VMCALLER).read_text())
    with (source / ENTRY).open("ab") as entry:
        entry.write(projected)
    projected_hash = digest((source / ENTRY).read_bytes())
    proof = output / "proof"
    command = [
        sys.executable, str(ROOT / "scripts/extract.py"),
        "--manifest", str(source / "Cargo.toml"), "--output", str(proof), "--name", NAME, "--check",
        "--bridge", str(EXAMPLE / "Bridge.lean"), "--external-models", str(EXAMPLE / "SourceModels"),
        "--include-rust", "stellar_xdr::generated::sc_error_type",
        "--include-rust", "stellar_xdr::generated::sc_error_code", "--opaque", "wasmi",
        "--cargo-arg=-p", "--cargo-arg=soroban-env-common", "--cargo-arg=--lib",
        "--cargo-arg=--features=std,wasmi", "--cargo-arg=--locked",
    ]
    for root in ROOTS:
        command.extend(("--root", f"crate::native_vmcaller_proof::{root}"))
    for theorem in THEOREMS:
        command.extend(("--theorem", theorem))
    for flag in ("charon", "aeneas", "aeneas_library"):
        if (value := getattr(args, flag)) is not None:
            command.extend((f"--{flag.replace('_', '-')}", str(value.resolve())))
    if args.offline:
        command.append("--cargo-arg=--offline")
    subprocess.run(command, env={**os.environ, "GIT_REVISION": revision}, check=True)

    translation = json.loads((proof / "translation.json").read_text())
    functions = {item["rust_name"]: item for item in translation["functions"]}
    for root in ROOTS:
        match = functions.get(f"{PREFIX}::{root}", {})
        if not match.get("is_local") or match.get("is_opaque") or match.get("source", {}).get("file") != ENTRY:
            raise ValueError(f"missing translated continuation root: {root}")
    opaque = {item["rust_name"] for item in translation["functions"] if item["is_opaque"]}
    if opaque != {WASMI_ADD_FUEL}:
        raise ValueError(f"unexpected external operations: {sorted(opaque)}")
    types = {item["rust_name"]: item for item in translation["types"]}
    external_types = {name for name, item in types.items() if item["lean_file"].endswith("External_Template.lean")}
    vmcaller = types.get("soroban_env_common::vmcaller_env::VmCaller", {})
    if external_types != {WASMI_CALLER} or vmcaller.get("source", {}).get("file") != VMCALLER:
        raise ValueError("expected a transparent pinned VmCaller and one external Caller")
    for enum in ("ScErrorType", "ScErrorCode"):
        variant = enum.removeprefix("ScError").lower()
        name = f"stellar_xdr::generated::sc_error_{variant}::{enum}"
        if not types.get(name, {}).get("source", {}).get("file", "").endswith(
            f"/stellar-xdr-{XDR_VERSION}/src/generated/sc_error_{variant}.rs"
        ):
            raise ValueError(f"missing pinned XDR enum: {enum}")

    evidence_path = proof / "extraction.json"
    evidence = json.loads(evidence_path.read_text())
    models = {
        f"{NAME}/Code/{file}": digest((EXAMPLE / "SourceModels" / file).read_bytes())
        for file in ("TypesExternal.lean", "FunsExternal.lean")
    }
    translated = evidence["translated_local_sources_sha256"]
    if (tuple(evidence["checked_theorems"]) != THEOREMS or not evidence["lean_build_checked"]
        or evidence["external_models_sha256"] != models or translated.get(ENTRY) != projected_hash
        or any(translated.get(path) != PINNED_SOURCES[path] for path in (ERROR, VAL))):
        raise ValueError("the extraction did not audit the expected VmCaller proof and error sources")

    report = {
        "scope": "pinned-vmcaller-lookup-and-caller-region-writeback",
        "protocol": inventory["protocol"],
        "host_revision": revision,
        "host_lock_sha256": digest(lock),
        "engine_version": inventory["wasmi"],
        "engine_archive_sha256": ENGINE_SHA256,
        "stellar_xdr_version": XDR_VERSION,
        "stellar_xdr_archive_sha256": XDR_SHA256,
        "upstream_sources_sha256": PINNED_SOURCES | {CALLER: caller_hash},
        "dispatcher_excerpts": excerpts,
        "borrow_body": borrow_body,
        "specialized_entry_sha256": projected_hash,
        "operation_interface": WASMI_ADD_FUEL,
        "type_interface": WASMI_CALLER,
        "missing_caller_error": {"type": "Context", "type_code": 2, "code": "InternalError",
                                 "error_code": 7, "payload": "0x0000000700000203"},
        "boundaries": [
            "The pinned Aeneas backend cannot return Result<&mut Caller, Error>. The checker specializes "
            "the original match to consume the Some borrow inside the branch and retains the None constructor.",
            "Caller.add_fuel and its region continuation are explicit projection interfaces. The proof "
            "carries both through the Option for a separately verified refill effect.",
            "HostError and trap conversions, the clean-fuel and budget supply checks, and the full Rust "
            "Caller/Store representation have separate correspondence obligations.",
        ],
        "extraction": {"file": "proof/extraction.json", "sha256": digest(evidence_path.read_bytes())},
    }
    path = output / "native-vmcaller.json"
    path.write_text(json.dumps(report, indent=2) + "\n")
    print(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--host", type=Path, required=True)
    parser.add_argument("--engine", type=Path, required=True, help="pinned soroban-wasmi .crate archive")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--charon", type=Path)
    parser.add_argument("--aeneas", type=Path)
    parser.add_argument("--aeneas-library", type=Path)
    parser.add_argument("--offline", action="store_true")
    try:
        check(parser.parse_args())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native VmCaller audit failed: {error}\n")


if __name__ == "__main__":
    main()
