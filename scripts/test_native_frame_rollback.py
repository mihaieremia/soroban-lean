#!/usr/bin/env python3
"""Audit Protocol 30 Host frame rollback after a returned error."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from extract import executable
from test_native_budget import digest
from test_native_refcell_effects import CHARON_VERSION, RUST_TOOLCHAIN


ROOT = Path(__file__).resolve().parents[1]
FRAME = "soroban-env-host/src/host/frame.rs"
HOST_SOURCES = {
    FRAME: "55fce1dfc160bdff39bb5ea7d9d57b8a7eb0edcc21d94b253544d7f0645e9221",
    "soroban-env-host/src/auth.rs": "8307d3aeaf9c1a7c8199d2107714aff9c298ae299475ec4470ad28ead446e91b",
    "soroban-env-host/src/events/internal.rs": "44c6828241d86a89af619d88026b57b38a7915632a8d163716c4afe9ac6743be",
    "soroban-env-host/src/storage.rs": "03831101eefc0fa9957ec690152f932aec42b3f9b7282e4a60da813dd756e3aa",
}
STD_SOURCES = {
    "alloc/src/vec/mod.rs": "d5e1d700f953dfa118a2686b90271013151e2f8c718f1e07c41cfda33d6b336e",
    "core/src/iter/adapters/skip.rs": "a15a15d28777632e32a65176aad530e9797ab1e86541aa2c3e206c94b91fb8d4",
    "core/src/slice/iter.rs": "6cb6156e617daf67ec15c5510ac58ee85b12cd0edbe4bceb9a4ad9d10f1e4021",
}
WRAPPER = b"""
#[allow(dead_code)]
pub(crate) fn native_frame_rollback_probe(
    host: &Host, frame: Frame, result: Result<Val, HostError>,
) -> Result<Val, HostError> {
    host.with_frame(frame, || result)
}
"""
FRAME_IMPL = "soroban_env_host::host::frame::{Host}"
EVENTS = "soroban_env_host::events::internal"
REVIEWED_DECLARATIONS = {
    "soroban_env_host::host::frame::native_frame_rollback_probe":
        "42618e23d7f095502d23ec5eb93a877b9d846d4d9e95571cf41e1bd1c219c4ef",
    f"{FRAME_IMPL}::with_frame": "a629cc37d73ea5dbaea8687fb5dbec840fb092a8c5921b7598dfbabc4b1d58a5",
    f"{FRAME_IMPL}::with_frame_and_initial_mem_charge":
        "2ebcd602f3c08e76818b2bfdb7ee598ef9b3a9404e166dc6cd6a2a78b7b5b9d4",
    f"{FRAME_IMPL}::push_context": "8b920a759e04fde507b69652d0082f755a953fa39a1ccd040d9f9923e00fa201",
    f"{FRAME_IMPL}::pop_context": "c04235bf377025234ea374c6bd828ff9a56c5499f4f7e5a6500414c3526a3565",
    f"{EVENTS}::{{InternalEventsBuffer}}::rollback":
        "196586859461542cb99b3ecccaa2264db0f5ddcc1e75da9c3b4490ed2d7e4d28",
    "soroban_env_host::auth::{AuthorizationManager}::pop_frame":
        "0fa507da175a63d36f51a6b4d29bba1b6c37bc707d2ff71854999db44b2fc581",
    "soroban_env_host::host::frame::RollbackPoint":
        "ae57afe598ad71489901e06d43774e63c1fdbf83911cf9e31e7238fbdada5b45",
    f"{EVENTS}::EventError": "5059df435693d0a1e32058663a4b931431b83669486d5ab5c2a399627b0e9071",
    f"{EVENTS}::InternalEventsBuffer": "a20c14430ba30deddbfa062f45005c0fd391b2b843a326c346878dec92907b90",
    "soroban_env_host::storage::Storage": "c6fd8791b68574d3538c2d6902d2ea6756e07cbcc2bb2b3c5af7dd1d28d97846",
}
THEOREMS = [f"NativeFrameRollback.{name}" for name in (
    "event_suffix_marked", "event_payloads_preserved", "restored_snapshot",
    "returned_error_routed", "cleanup_error_precedes",
)]


def archive_host(checkout, revision, directory):
    directory.mkdir(parents=True)
    with tempfile.TemporaryFile() as archive:
        subprocess.run(["git", "-C", checkout, "archive", revision], stdout=archive, check=True)
        archive.seek(0)
        subprocess.run(["tar", "-xf", "-", "-C", directory], stdin=archive, check=True)
    for source, expected in HOST_SOURCES.items():
        if digest((directory / source).read_bytes()) != expected:
            raise ValueError(f"pinned host source changed: {source}")

    # The extraction starts at a Rust function because Charon does not accept
    # inherent methods as start paths. The production bodies remain untouched.
    with (directory / FRAME).open("ab") as entry:
        entry.write(b"\n" + WRAPPER)


def audit_declarations(text):
    for name, expected in REVIEWED_DECLARATIONS.items():
        comment = f"\n// Full name: {name}\n"
        marker = comment if comment in text else f"\nfn {name}<"
        _, header, tail = text.partition(marker)
        body, close, _ = tail.partition("\n}\n")
        if not header or not close or text.count(marker) != 1:
            raise ValueError(f"reviewed LLBC declaration absent or ambiguous: {name}")
        if digest((header.lstrip("\n") + body + close).encode()) != expected:
            raise ValueError(f"reviewed LLBC declaration changed: {name}")


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty evidence directory: {output}")
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_bytes())
    revision = inventory["host_revision"]
    charon = executable(args.charon, "charon")
    for command, expected in (("version", CHARON_VERSION), ("toolchain-version", RUST_TOOLCHAIN)):
        if subprocess.check_output([charon, command], text=True).strip() != expected:
            raise ValueError(f"unexpected Charon {command}, expected {expected}")
    sysroot = Path(subprocess.check_output([charon, "toolchain-path"], text=True).strip())
    for source, expected in STD_SOURCES.items():
        if digest((sysroot / "lib/rustlib/src/rust/library" / source).read_bytes()) != expected:
            raise ValueError(f"pinned Rust std source changed: {source}")

    source = output / "source"
    archive_host(args.host.resolve(), revision, source)
    llbc = output / "frame.llbc"
    wrapper = "crate::host::frame::native_frame_rollback_probe"
    with (output / "extraction.log").open("w") as log:
        subprocess.run([
            charon, "cargo", "--precise-drops", "--sysroot", "default", "--dest-file", llbc,
            "--start-from", wrapper, "--opaque", "crate", "--include", wrapper,
            "--include", "crate::host::frame::_::with_frame",
            "--include", "crate::host::frame::_::with_frame_and_initial_mem_charge",
            "--include", "crate::host::frame::_::push_context", "--include", "crate::host::frame::_::pop_context",
            "--include", "crate::host::frame::RollbackPoint", "--include", "crate::host::frame::Context",
            "--include", "crate::storage::Storage", "--include", "crate::events::internal::InternalEventsBuffer",
            "--include", "crate::events::internal::EventError", "--include", "crate::events::internal::_::rollback",
            "--include", "crate::auth::_::pop_frame", "--", "-p", "soroban-env-host", "--lib", "--locked",
        ], cwd=source, env={**os.environ, "GIT_REVISION": revision},
            stdout=log, stderr=subprocess.STDOUT, check=True)
    extraction = json.loads(llbc.read_bytes())
    if extraction["has_errors"]:
        raise ValueError("Charon recorded extraction errors")
    pretty = subprocess.check_output([
        charon, "pretty-print", "--include-safety", "--hide-storage-statements", llbc,
    ])
    (output / "frame.llbc.txt").write_bytes(pretty)
    audit_declarations(pretty.decode())

    proof = output / "proof"
    bridge = proof / "FrameRollback.lean"
    proof.mkdir()
    shutil.copyfile(ROOT / "examples/native-frame-rollback/FrameRollback.lean", bridge)
    audits = [line.split()[1] for line in bridge.read_text().splitlines()
              if line.startswith("#audit_soroban_theorem ")]
    if audits != THEOREMS:
        raise ValueError("the frame rollback proof audits changed")
    subprocess.run(["lake", "build", "SorobanLean.ProofAudit"], cwd=ROOT, check=True)
    subprocess.run([
        "lake", "env", "lean", f"--root={proof}", "-o", bridge.with_suffix(".olean"), bridge,
    ], cwd=ROOT, check=True)

    report = output / "native-frame-rollback.json"
    report.write_text(json.dumps({
        "scope": "reviewed-pinned-llbc-frame-rollback-before-authorization-cleanup",
        "host_revision": revision,
        "protocol": inventory["protocol"],
        "rust_toolchain": RUST_TOOLCHAIN,
        "charon_version": CHARON_VERSION,
        "targets": sorted(target["key"] for target in extraction["translated"]["target_information"]),
        "host_sources_sha256": HOST_SOURCES,
        "std_sources_sha256": STD_SOURCES,
        "reviewed_declarations_sha256": REVIEWED_DECLARATIONS,
        "llbc_sha256": digest(llbc.read_bytes()),
        "pretty_llbc_sha256": digest(pretty),
        "proof_source_sha256": digest(bridge.read_bytes()),
        "checked_theorems": audits,
        "boundaries": [
            "Production configuration without recording mode or test hooks.",
            "Starts on the returned-error branch after the frame push and normal lifecycle hooks.",
            "Projects successful context, storage, and event borrows and standard Vec, clone, and iterator effects.",
            "Observes restored Storage.map, the current footprint, and flagged event suffix at authorization cleanup.",
            "The saved snapshot is passed to AuthorizationManager.pop_frame. Tracker rollback, memory refund, and post-pop checks enter as cleanup effects.",
            "Contract error decoding, trace failures, Rust unwind, and transaction publication are outside this projection.",
        ],
    }, indent=2) + "\n")
    print(report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--host", type=Path, required=True, help="checkout containing the pinned host revision")
    parser.add_argument("--charon", type=Path, help="pinned Charon binary")
    parser.add_argument("--output", type=Path, required=True, help="empty evidence directory")
    try:
        check(parser.parse_args())
    except (OSError, KeyError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native frame rollback audit failed: {error}\n")
