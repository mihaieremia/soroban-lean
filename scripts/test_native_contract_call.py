#!/usr/bin/env python3
"""Translate pinned native call and try_call and replay the Lean result proofs."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

from extract import ROOT, build_package, digest, executable, install_external_models
from test_native_contract_call_inputs import ENTRY, INCLUDES, WRAPPER, archive_source
from test_native_refcell_effects import CHARON_VERSION, RUST_TOOLCHAIN


PACKAGE = "NativeContractCall"
EXAMPLE = ROOT / "examples/native-contract-call"
MODELED_CONSTANTS = {
    "soroban-env-common/src/val.rs": "c236111a028b7dcde91dfc1e816ed22f5eabe94b95499d03fccf089a73b6ef8e",
}
EXTRA_INCLUDES = (
    "crate::host::error::HostError",
    "crate::host::frame::ContractReentryMode",
    "soroban_env_common::error::Error",
    "soroban_env_common::error::_::as_val",
    "soroban_env_common::error::_::to_val",
    "soroban_env_common::error::_::from_major_minor",
    "soroban_env_common::val::Val",
    "soroban_env_common::val::_::has_major",
    "soroban_env_common::val::_::has_minor",
    "soroban_env_common::val::_::get_major",
    "soroban_env_common::val::_::get_minor",
    "soroban_env_common::val::_::get_body",
    "soroban_env_common::val::_::from_major_minor_and_tag",
    "soroban_env_common::val::_::from_body_and_tag",
)
THEOREMS = [f"{PACKAGE}.{name}" for name in ("recoverable_matches", "call_projects")]


def check(args):
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    if any(output.iterdir()):
        raise ValueError(f"choose an empty evidence directory: {output}")
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_bytes())
    revision = inventory["host_revision"]
    charon = executable(args.charon, "charon")
    aeneas = executable(args.aeneas, "aeneas")
    for command, expected in (("version", CHARON_VERSION), ("toolchain-version", RUST_TOOLCHAIN)):
        if subprocess.check_output([charon, command], text=True).strip() != expected:
            raise ValueError(f"unexpected Charon {command}, expected {expected}")

    # The auxiliary Rust receiver name avoids shadowing Aeneas's host namespace.
    wrapper = WRAPPER.replace("    host: &Host,", "    receiver: &Host,").replace("(host, caller", "(receiver, caller")
    source = output / "source"
    imports = archive_source(args.host.resolve(), revision, source, wrapper)
    for path, sha256 in MODELED_CONSTANTS.items():
        if digest(source / path) != sha256:
            raise ValueError(f"reviewed constant source changed: {path}")
    llbc = output / "call.llbc"
    command = [charon, "cargo", "--preset=aeneas", "--sysroot", "default", "--dest-file", llbc,
               "--start-from", ENTRY, "--opaque", "crate"]
    for item in (*INCLUDES, *EXTRA_INCLUDES):
        command.extend(("--include", item))
    with (output / "charon.log").open("w") as log:
        subprocess.run([*command, "--", "-p", "soroban-env-host", "--lib", "--locked"],
                       cwd=source, env={**os.environ, "GIT_REVISION": revision},
                       stdout=log, stderr=subprocess.STDOUT, check=True)
    extraction = json.loads(llbc.read_bytes())
    if extraction["has_errors"]:
        raise ValueError("Charon reported extraction errors")

    proof = output / "proof"
    proof.mkdir()
    subdir = f"{PACKAGE}/Code"
    with (output / "aeneas.log").open("w") as log:
        subprocess.run([aeneas, "-backend", "lean", "-use-lean-modules", "false",
                        "-dest", proof, "-subdir", subdir, "-namespace", f"{PACKAGE}.Code",
                        "-split-files", "-abort-on-error", llbc], stdout=log, stderr=subprocess.STDOUT,
                       check=True)
    generated = {p.name: digest(p) for p in sorted((proof / subdir).glob("*.lean"))}
    missing, models = install_external_models(proof / subdir, EXAMPLE / "RecoveryModels")
    if missing or set(models) != {f"{subdir}/{name}.lean" for name in ("TypesExternal", "FunsExternal")}:
        raise ValueError(f"unexpected Aeneas external declarations: {missing}, {sorted(models)}")

    bridge = proof / f"{PACKAGE}.lean"
    shutil.copyfile(EXAMPLE / "Recovery.lean", bridge)
    audits = [line.split()[1] for line in bridge.read_text().splitlines()
              if line.startswith("#audit_soroban_theorem ")]
    if audits != THEOREMS:
        raise ValueError("native call proof audits changed")
    build_package(argparse.Namespace(name=PACKAGE, aeneas_library=args.aeneas_library), proof)
    subprocess.run(["lake", "build"], cwd=proof, check=True)

    report = output / "native-contract-call.json"
    report.write_text(json.dumps({
        "scope": "translated-native-call-control-flow-with-projected-host-effects",
        "protocol": inventory["protocol"],
        "host_revision": revision,
        "imports": imports,
        "charon_version": CHARON_VERSION,
        "rust_toolchain": RUST_TOOLCHAIN,
        "aeneas_sha256": digest(Path(aeneas)),
        "wrapper_sha256": hashlib.sha256(wrapper.encode()).hexdigest(),
        "modeled_constants_source_sha256": MODELED_CONSTANTS,
        "llbc_sha256": digest(llbc),
        "generated_lean_sha256": generated,
        "external_models_sha256": models,
        "proof_sha256": digest(bridge),
        "checked_theorems": audits,
        "boundaries": [
            "Typed host calls after guest ABI admission.",
            "Vector unpack, contract ID resolution and child execution modeled by their supplied return values.",
            "Diagnostic side effects, nested frame state, gas, and Rust drop or unwinding semantics remain outside this projection.",
        ],
    }, indent=2) + "\n")
    print(report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--host", type=Path, required=True)
    parser.add_argument("--charon", type=Path)
    parser.add_argument("--aeneas", type=Path)
    parser.add_argument("--aeneas-library", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    try:
        check(parser.parse_args())
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native contract call audit failed: {error}\n")
