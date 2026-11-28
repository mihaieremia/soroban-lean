#!/usr/bin/env python3
"""Audit the pinned ledger RefCell shared-borrow lifecycle and getter result."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

from extract import executable
from test_native_ledger_context import ROOT, SOURCES, archive, check as check_native_ledger, digest
from test_native_refcell_effects import CHARON_VERSION, RC_DROP, RUST_TOOLCHAIN, STD_SOURCES


EXAMPLE = ROOT / "examples/native-ledger-context"
NAME = "NativeLedgerContext"
BORROW = "core::cell::{RefCell<T>}::try_borrow"
DROP = "core::cell::{impl Drop for BorrowRef<'_0>}::drop"
WITH_ERROR = "soroban_env_host::host::error::TryBorrowOrErr::try_borrow_or_err_with"
BORROW_OR_ERROR = "soroban_env_host::host::error::{impl TryBorrowOrErr<T> for RefCell<T>}::try_borrow_or_err"
HOST = "soroban_env_host::host::{Host}::"
VERSION = f"{HOST}get_ledger_protocol_version"
OPAQUE = (RC_DROP, "crate::host::error::_::error", "crate::host::error::_::err")
STDLIB_SOURCES = {
    **STD_SOURCES,
    "core/src/option.rs": "2f248fbebf89dad9730d0488f3300c97ae720b5162b88a67f657257954d573d7",
    "core/src/result.rs": "7f23a9f38da4fc06aaee76066e468d51d4da279f2325f44a8335186420f9ee6c",
}
# Whole bodies include the pointer origin and the drop order on both normal branches.
REVIEWED_BODIES = {
    BORROW: "fdddcd755e5972e6ce38219c16226773cd8cfc5a7a14b866378c313baf642d2f",
    DROP: "60f3d8eb1424ba8ae95d337ecf6ef4428cd72b4f5ecceccfb26091d8eadc497e",
    "core::cell::BorrowRef::{impl Destruct for BorrowRef<'b>}::drop_glue":
        "733a816766ff8889464cbe3884913afcac930f7e8c2674ca323017a01521361b",
    "core::cell::Ref::{impl Destruct for Ref<'b, T>}::drop_glue":
        "b01697f0f24486496b14410e56165c428321db816e6266bcd15548b008708400",
    "core::cell::{impl Deref<T> for Ref<'_0, T>}::deref":
        "672b9a4e28a67bef7e2d87feb82eeb569d192ffc3a114d197ddc349aa783d093",
    "alloc::rc::{impl Deref<T> for Rc<T>}::deref":
        "4005da70635ddd9df49f0e3e2e88d8fae090c3b86516840fd9843c0cb4476457",
    "core::option::{Option<T>}::as_ref":
        "4312de1d0f495ac1f80109a5faac81cabd3269dd19fc41fddcb4086cfd5f8b8d",
    "core::result::{impl Try for Result<T, E>}::branch":
        "f63c93ad2bb53d01ec7246046e586f973b4bf9aabdfe5135fcc82c54e083b867",
    "core::result::{impl FromResidual<Result<!, E>> for Result<T, F>}::from_residual":
        "e11602d46b5b9e5147743f153e5911c76e04a01b47e32ff5bdca3a0a987f751e",
    WITH_ERROR: "865494b83f6f871600d7890a0a86bab91bcce965e766c24f12189c9f2d2205f9",
    WITH_ERROR + "::{impl FnOnce<(soroban_env_common::error::Error,), HostError> for "
    + WITH_ERROR + "::{closure}<'_0, '_1, Self, T>}::call_once":
        "c36ed5f7b114a1b755158ed32bf4b94c7a2ddb0e8f1f2101b5c62fd6187c71f7",
    BORROW_OR_ERROR: "24cd4ede8fcd1a5fd06550f3efeed55e223c89e5630fb6a8b57c6be262b35382",
    BORROW_OR_ERROR + "::{impl FnOnce<(BorrowError,), soroban_env_common::error::Error> for "
    "impl_TryBorrowOrErr_for_RefCell::try_borrow_or_err::{closure}<T>}::call_once":
        "4d15e36a5b4e88cde03aed706a72395d94127bac96c1c4e8c1eec56df13fa9fa",
    HOST + "try_borrow_ledger": "5088db6013b3627a8aea25af2a6f0ca90c1bfb3d72cb6e9a5bfb311b2e60bfac",
    HOST + "with_ledger_info": "e4111956ac61d5a4f851d65580d354ee6e0f21ace30af575659a527772bbe705",
    VERSION: "a2587bc5ccc815e7c12d70a0d968278c9d77e87c33af1ab295277fe262f5a6cd",
    VERSION + "::{impl FnOnce<(&'_0 LedgerInfo,), Result<u32, HostError>> for "
    + VERSION + "::{closure}}::call_once":
        "be79d6dac3b6f1fdcd6881b2f5acfc5b2122df5638e77162221c33e40adcb208",
}
THEOREMS = tuple(f"{NAME}.SharedBorrow.{theorem}" for theorem in (
    "canBorrow_iff", "held_count", "release_held", "readWith_preserves_cell", "version_available",
    "version_exclusively_contended", "version_reader_limit", "version_missing_ledger",
    "readWith_matches_native", "version_matches_native", "version_import_matches_native",
))


def read_bodies(llbc_text):
    bodies = {}
    for name, expected in REVIEWED_BODIES.items():
        marker = f"// Full name: {name}\n"
        body, close, _ = llbc_text.partition(marker)[2].partition("\n}\n")
        if not close or llbc_text.count(marker) != 1 or digest((body + close).encode()) != expected:
            raise ValueError(f"reviewed shared-borrow LLBC body drifted: {name}")
        bodies[name] = body
    return bodies


def read_counters(bodies):
    operations = {
        "acquireStep": (BORROW, r" wrap\.\+ const (-?\d+)isize\n"),
        "readingThreshold": (BORROW, r" > const (-?\d+)isize\n"),
        "releaseStep": (DROP, r" wrap\.- const (-?\d+)isize\n"),
    }
    counters = {}
    for field, (name, pattern) in operations.items():
        values = re.findall(pattern, bodies[name])
        if len(values) != 1:
            raise ValueError(f"cannot read {field} from the checked LLBC body {name}")
        counters[field] = int(values[0])
    return counters


def toolchain(charon):
    if subprocess.check_output([charon, "version"], text=True).strip() != CHARON_VERSION:
        raise ValueError(f"use Charon {CHARON_VERSION}")
    if subprocess.check_output([charon, "toolchain-version"], text=True).strip() != RUST_TOOLCHAIN:
        raise ValueError(f"use Rust {RUST_TOOLCHAIN}")
    sysroot = Path(subprocess.check_output([charon, "toolchain-path"], text=True).strip())
    for source, expected in STDLIB_SOURCES.items():
        rust_source = sysroot / "lib/rustlib/src/rust/library" / source
        if digest(rust_source.read_bytes()) != expected:
            raise ValueError(f"unexpected Rust std source hash: {source}")
    rustc = sysroot / "bin/rustc"
    version = subprocess.check_output([rustc, "-vV"], text=True)
    target, = re.findall(r"(?m)^host: (.+)$", version)
    cfg = subprocess.check_output([rustc, "--print", "cfg", "--target", target], text=True)
    if 'target_pointer_width="64"' not in cfg.splitlines():
        raise ValueError("the shared-borrow proof requires a 64-bit Rust target")
    return target


def extract_lifecycle(charon, source, output, revision, target):
    llbc = output / "shared-borrow.llbc"
    command = [
        charon, "cargo", "--preset=aeneas", "--precise-drops", "--sysroot", "default",
        "--dest-file", llbc, "--start-from", "crate::host::_::get_ledger_protocol_version",
    ]
    for flag, items in (("--include", ("core::cell", "core::ptr::non_null", "alloc::rc")), ("--opaque", OPAQUE)):
        for item in items:
            command.extend((flag, item))
    command.extend(("--", "-p", "soroban-env-host", "--lib", "--locked", "--target", target))
    with (output / "charon-extraction.log").open("w") as log:
        subprocess.run(command, cwd=source, check=True, env={**os.environ, "GIT_REVISION": revision},
                       stdout=log, stderr=subprocess.STDOUT)
    if json.loads(llbc.read_bytes())["has_errors"]:
        raise ValueError("Charon reported errors in the ledger lifecycle LLBC")
    text = subprocess.check_output([charon, "pretty-print", "--include-safety",
                                    "--hide-storage-statements", llbc], text=True)
    (output / "shared-borrow.llbc.txt").write_text(text)
    return llbc, text


def build_bridge(proof, counters):
    generated = proof / NAME / "SharedBorrowMir.lean"
    generated.write_text(
        "-- Generated from the checked Rust target and shared-borrow LLBC.\n"
        f"namespace {NAME}.SharedBorrowMir\n\ndef pointerWidth : Nat := 64\n"
        + "".join(f"def {name} : Int := {value}\n" for name, value in counters.items())
        + f"\nend {NAME}.SharedBorrowMir\n"
    )
    bridge = proof / NAME / "SharedBorrow.lean"
    shutil.copyfile(EXAMPLE / "SharedBorrow.lean", bridge)
    target = proof / f"{NAME}.lean"
    target.write_text(f"import {NAME}.SharedBorrow\n" + target.read_text() +
                      "".join(f"#audit_soroban_theorem {name}\n" for name in THEOREMS))
    subprocess.run(["lake", "build"], cwd=proof, check=True)
    return {file.name: digest(file.read_bytes()) for file in (generated, bridge)}


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty output directory: {output}")
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_text())
    revision = inventory["host_revision"]
    charon, aeneas = executable(args.charon, "charon"), executable(args.aeneas, "aeneas")
    rust_target = toolchain(charon)
    source = output / "source"
    archive(args.host, revision, source)
    llbc, text = extract_lifecycle(charon, source, output, revision, rust_target)
    counters = read_counters(read_bodies(text))
    with (output / "aeneas-direct.log").open("w") as log:
        direct = subprocess.run([aeneas, "-backend", "lean", "-eval-drops", "-dest", output / "direct",
                                 "-abort-on-error", llbc], stdout=log, stderr=subprocess.STDOUT, check=False)

    ledger = output / "ledger"
    check_native_ledger(argparse.Namespace(**{**vars(args), "output": ledger}))
    bridge = build_bridge(ledger / "proof", counters)
    ledger_report = ledger / "native-ledger-context.json"
    report = {
        "scope": "reviewed-llbc-normal-path-ledger-shared-borrow",
        "protocol": inventory["protocol"],
        "host_revision": revision,
        "rust_toolchain": RUST_TOOLCHAIN,
        "rust_target": rust_target,
        "charon_version": CHARON_VERSION,
        "opaque_items": OPAQUE,
        "pinned_host_sources_sha256": SOURCES,
        "std_sources_sha256": STDLIB_SOURCES,
        "reviewed_bodies_sha256": REVIEWED_BODIES,
        "llbc_sha256": digest(llbc.read_bytes()),
        "pretty_llbc_sha256": digest(text.encode()),
        "counter_operations": counters,
        "aeneas_direct_exit_status": direct.returncode,
        "proof_sources_sha256": bridge,
        "native_ledger_report_sha256": digest(ledger_report.read_bytes()),
        "checked_theorems": THEOREMS,
        "assumptions": ["live Host Rc and Rust raw-pointer projection laws", "normal return",
                        "callbacks and diagnostic processing preserve this ledger RefCell",
                        "diagnostics are abstracted to the same Context/InternalError payload"],
    }
    evidence = output / "native-ledger-shared-borrow.json"
    evidence.write_text(json.dumps(report, indent=2) + "\n")
    print(evidence)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("host", "output", "charon", "aeneas", "aeneas-library"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    try:
        check(parser.parse_args())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native ledger shared-borrow audit failed: {error}\n")


if __name__ == "__main__":
    main()
