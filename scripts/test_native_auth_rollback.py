#!/usr/bin/env python3
"""Audit the pinned enforcing authorization rollback for one leaf tracker."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from extract import executable
from test_native_budget import digest
from test_native_frame_rollback import STD_SOURCES as FRAME_STD_SOURCES
from test_native_frame_rollback import THEOREMS as FRAME_THEOREMS
from test_native_refcell_effects import CHARON_VERSION, RUST_TOOLCHAIN, STD_SOURCES as CELL_STD_SOURCES


ROOT = Path(__file__).resolve().parents[1]
AUTH = "soroban-env-host/src/auth.rs"
AUTH_SHA256 = "8307d3aeaf9c1a7c8199d2107714aff9c298ae299475ec4470ad28ead446e91b"
STD_SOURCES = {**CELL_STD_SOURCES, "alloc/src/vec/mod.rs": FRAME_STD_SOURCES["alloc/src/vec/mod.rs"]}
WRAPPER = b"""
#[allow(dead_code)]
pub(crate) fn native_auth_rollback_probe(
    manager: &AuthorizationManager, host: &Host,
) -> Result<(), HostError> {
    let snapshot = manager.snapshot(host)?;
    manager.pop_frame(host, Some(snapshot))
}
"""
DECLARATIONS = {
    "native_auth_rollback_probe": "577e0f0025a6e84aaf8db6a8399828e439c7aa838a4c48b7a70a489d828903cd",
    "{AuthorizationManager}::snapshot": "fe8c20f4aba6de355b906ba00087dfd0f3321599e6054695dd1e7b48121bab4c",
    "{AuthorizationManager}::rollback": "a8760a0513c7ab8c1b2d0a5f6249cece719640e10f99f082b683f1d19a3f6317",
    "{AuthorizationManager}::pop_frame": "0fa507da175a63d36f51a6b4d29bba1b6c37bc707d2ff71854999db44b2fc581",
    "{AuthorizedInvocation}::snapshot": "c9ae140ca6734ac1853a6c8064da1794fa9438af3d5154b3de7e0540fa53b2af",
    "{AuthorizedInvocation}::rollback": "b1021ac4dacdbff37c688b495ac2ee8d1a9ed2e5b5d5fcdea2fef5383ea40f3c",
    "{InvocationTracker}::snapshot": "89f17edf58e32156bfbfdf16780e859bc24312299a33ae7d11563ce83ab9a6c1",
    "{InvocationTracker}::rollback": "72927218af67cf28c09364f509212a4010a6968769f67badf88c6387ff68325b",
    "{InvocationTracker}::pop_frame": "043d0d5d30f26f9a1c9b8503f7134d5236950f2f8f3ee058132dc26585e76f8f",
    "{AccountAuthorizationTracker}::snapshot": "81963cc4941c2bf789b34c2e9390a0664ce3ccb02e73ba3c7c440358be726ef1",
    "{AccountAuthorizationTracker}::rollback": "03a45db3a820f7ee19e03388b8864d61d156d18655406d3aa0eccee386c2aced",
    "{AccountAuthorizationTracker}::pop_frame": "8602db40e9a2edd066386b88b6c9ea0ee384f38b08ca47c8bcff44331cc078eb",
    "{AccountAuthorizationCredentials}::delegated_auth_tracker":
        "9cb677c7638e76557173b11030ecc42c4f253eb60e7d5dbe4bf2064cf0c65ac1",
    "AuthorizationManagerSnapshot": "bdd9bf1671855b845886ad386a80722c261318f3b04838c44bcfb4455f198d7d",
    "AccountTrackersSnapshot": "b4a8cbe823032a478c91ae3f305955f37f32e7b1affaf9989ba8354bf50141b5",
    "AuthorizationMode": "e56db7704c4e2a5af2863b6dcb925965c0ff7b8e3ab7711043a257f9841e4472",
    "AccountAuthorizationCredentials": "c2b91e04220529af217c9a8a7ebd03a58e273e9b95c51e5757897729a7e5c771",
    "AccountAuthorizationTrackerSnapshot": "b8c05e5c2a3ad4d0c4f7992236722063517fc3932bfb6de9d2d43d1bea3cbac6",
    "AuthorizedInvocationSnapshot": "c38d861c5a21216b41dbeb73d58ccd97f4dc88e562ff7aa1b9864b3e4408bc71",
}
REVIEWED_DECLARATIONS = {f"soroban_env_host::auth::{name}": sha for name, sha in DECLARATIONS.items()}
THEOREMS = [f"NativeAuthRollback.{name}" for name in (
    "capture_snapshot_index", "wrong_count_preserves_manager", "absent_snapshot_skips_busy_tracker",
    "present_snapshot_requires_mutable_borrow", "bad_leaf_writes_exhaustion_before_error",
    "unexhausted_leaf_restored_and_popped", "failed_frame_restores_leaf",
)]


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


def archive_host(checkout, revision, directory):
    directory.mkdir(parents=True)
    with tempfile.TemporaryFile() as archive:
        subprocess.run(["git", "-C", checkout, "archive", revision], stdout=archive, check=True)
        archive.seek(0)
        subprocess.run(["tar", "-xf", "-", "-C", directory], stdin=archive, check=True)
    auth = directory / AUTH
    if digest(auth.read_bytes()) != AUTH_SHA256:
        raise ValueError(f"pinned host source changed: {AUTH}")
    # The wrapper merely exposes both private snapshot and pop call graphs.
    with auth.open("ab") as entry:
        entry.write(b"\n" + WRAPPER)


def check_frame_evidence(path, inventory):
    frame_report = path / "native-frame-rollback.json"
    report = json.loads(frame_report.read_bytes())
    if (report["host_revision"], report["protocol"]) != (inventory["host_revision"], inventory["protocol"]):
        raise ValueError("frame rollback evidence differs from the pinned protocol and host")
    frame_source = ROOT / "examples/native-frame-rollback/FrameRollback.lean"
    if report["proof_source_sha256"] != digest(frame_source.read_bytes()) or report["checked_theorems"] != FRAME_THEOREMS:
        raise ValueError("frame rollback proof differs from the audited source")
    return frame_report, frame_source


def check_lean(proof, frame_source, reuse):
    project = reuse.resolve() if reuse else ROOT
    if reuse:
        sources = ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "SorobanLean.lean")
        sources = [*sources, *(path.relative_to(ROOT) for path in (ROOT / "SorobanLean").rglob("*.lean"))]
        for source in sources:
            if digest((project / source).read_bytes()) != digest((ROOT / source).read_bytes()):
                raise ValueError(f"reused Lean project source differs: {source}")
    proof.mkdir()
    frame = proof / "NativeFrameRollback.lean"
    bridge = proof / "AuthRollback.lean"
    shutil.copyfile(frame_source, frame)
    shutil.copyfile(ROOT / "examples/native-auth-rollback/AuthRollback.lean", bridge)
    audits = [line.split()[1] for line in bridge.read_text().splitlines()
              if line.startswith("#audit_soroban_theorem ")]
    if audits != THEOREMS:
        raise ValueError("authorization rollback proof audits changed")
    subprocess.run(["lake", "build", "SorobanLean.ProofAudit"], cwd=project, check=True)
    env = {**os.environ, "LEAN_PATH": str(proof)}
    for module in (frame, bridge):
        subprocess.run([
            "lake", "env", "lean", f"--root={proof}", "-o", module.with_suffix(".olean"), module,
        ], cwd=project, env=env, check=True)
    return bridge, audits


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty evidence directory: {output}")
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_bytes())
    revision = inventory["host_revision"]
    frame_report, frame_source = check_frame_evidence(args.frame_evidence.resolve(), inventory)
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
    llbc = output / "auth.llbc"
    wrapper = "crate::auth::native_auth_rollback_probe"
    includes = (
        wrapper, "_::snapshot", "_::rollback", "_::pop_frame", "_::delegated_auth_tracker",
        "AuthorizationManager", "AuthorizationManagerSnapshot", "AccountTrackersSnapshot", "AuthorizationMode",
        "AccountAuthorizationCredentials", "AccountAuthorizationTracker", "AccountAuthorizationTrackerSnapshot",
        "InvocationTracker", "AuthorizedInvocation", "AuthorizedInvocationSnapshot",
    )
    command = [
        charon, "cargo", "--precise-drops", "--sysroot", "default", "--dest-file", llbc,
        "--start-from", wrapper, "--opaque", "crate",
    ]
    for item in includes:
        command.extend(("--include", item if item == wrapper else f"crate::auth::{item}"))
    with (output / "extraction.log").open("w") as log:
        subprocess.run([*command, "--", "-p", "soroban-env-host", "--lib", "--locked"],
                       cwd=source, env={**os.environ, "GIT_REVISION": revision},
                       stdout=log, stderr=subprocess.STDOUT, check=True)
    extraction = json.loads(llbc.read_bytes())
    if extraction["has_errors"]:
        raise ValueError("Charon recorded extraction errors")
    pretty = subprocess.check_output([
        charon, "pretty-print", "--include-safety", "--hide-storage-statements", llbc,
    ])
    (output / "auth.llbc.txt").write_bytes(pretty)
    audit_declarations(pretty.decode())
    bridge, audits = check_lean(output / "proof", frame_source, args.reuse_lean_project)

    report = output / "native-auth-rollback.json"
    report.write_text(json.dumps({
        "scope": "reviewed-pinned-llbc-enforcing-single-account-tracker-leaf-rollback",
        "host_revision": revision,
        "protocol": inventory["protocol"],
        "rust_toolchain": RUST_TOOLCHAIN,
        "charon_version": CHARON_VERSION,
        "targets": sorted(target["key"] for target in extraction["translated"]["target_information"]),
        "host_source_sha256": {AUTH: AUTH_SHA256},
        "std_sources_sha256": STD_SOURCES,
        "reviewed_declarations_sha256": REVIEWED_DECLARATIONS,
        "llbc_sha256": digest(llbc.read_bytes()),
        "pretty_llbc_sha256": digest(pretty),
        "frame_report_sha256": digest(frame_report.read_bytes()),
        "proof_source_sha256": digest(bridge.read_bytes()),
        "checked_theorems": audits,
        "boundaries": [
            "One enforcing account tracker with no delegated credentials, a leaf invocation, and no invoker trackers.",
            "Projects successful manager borrows, standard RefCell guards, and Vec indexing and pop operations.",
            "Snapshot creation projects successful metered allocation and capture when the individual tracker is readable.",
            "Frame composition assumes the enclosing context check, memory refund, and final depth check succeed.",
            "The Lean rejection variants distinguish branches mapped by the native code to Auth/InternalError.",
        ],
    }, indent=2) + "\n")
    print(report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--host", type=Path, required=True, help="checkout containing the pinned host revision")
    parser.add_argument("--frame-evidence", type=Path, required=True, help="checked frame rollback evidence directory")
    parser.add_argument("--charon", type=Path, help="pinned Charon binary")
    parser.add_argument("--reuse-lean-project", type=Path, help="local Lean project with byte-identical sources")
    parser.add_argument("--output", type=Path, required=True, help="empty evidence directory")
    try:
        check(parser.parse_args())
    except (OSError, KeyError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native authorization rollback audit failed: {error}\n")
