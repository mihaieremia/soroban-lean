#!/usr/bin/env python3
"""Audit the three post-preflight Wasmi Store RefCell guards in Protocol 30."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from extract import executable
from test_native_budget import digest
from test_native_refcell_effects import CHARON_VERSION, RUST_TOOLCHAIN, STD_SOURCES


ROOT = Path(__file__).resolve().parents[1]
NAME = "NativeDispatchX2.StoreBorrow"
VM = "soroban-env-host/src/vm.rs"
HOST_SOURCES = {
    VM: "dcaa075b50bb4aa900ef1dec78a715fcdcb2e189f80d61a85cc03aa9d5676ae0",
    "soroban-env-host/src/host/error.rs": "6d4fa87584f3dc60588f83ac2bc359f8b89f6ca2b89b6bbfc34a32f854155faa",
}
WRAPPER = b"""
#[allow(dead_code)]
pub(crate) fn native_vm_store_borrow(
    vm: &Rc<Vm>, host: &Host, symbol: &Symbol, inputs: &[wasmi::Value], allow_missing: bool,
) -> Result<Val, HostError> {
    vm.metered_func_call(host, symbol, inputs, allow_missing)
}
"""
METERED_CALL = "soroban_env_host::vm::{Vm}::metered_func_call"
BORROW = "core::cell::{RefCell<T>[TraitClause0, TraitClause1]}::try_borrow_mut"
DROP = "core::cell::{impl Drop for BorrowRefMut<'_0>}::drop"
HELPER = (
    "soroban_env_host::host::error::{impl TryBorrowOrErr<T> for "
    "RefCell<T>[TraitClause0::ImpliedClause0, TraitClause1]}::try_borrow_mut_or_err"
)
HELPER_CLOSURE = (
    HELPER + "::{impl FnOnce<(BorrowMutError,)> for impl_TryBorrowOrErr_for_RefCell"
    "::try_borrow_mut_or_err::{closure}<T>[TraitClause0, TraitClause1]}::call_once"
)
# Whole bodies pin the same Store field projection, the normal guard drops on
# five result paths, and the position of call-result inspection after settlement.
REVIEWED_BODIES = {
    METERED_CALL: "3aa7c5f900f6001fcc6023b76bf0c533c1a3554f37bf58fac83c899459e256fd",
    "soroban_env_host::vm::native_vm_store_borrow": "35c085e62d2202efa0c647d7e94729c927c0dd6f226a7ec0da00634a2dfbd382",
    BORROW: "521d98a2f439d062b91124f6da0503c62ecc0e6ed018e9a1e12e43d8a08dd70f",
    DROP: "f0ac42b4798c71b7951c60c627500b90f920c271a535e3f036be4f7e3b128fca",
    "core::cell::BorrowRefMut::{impl Destruct for BorrowRefMut<'b>}::drop_glue":
        "60a354df2ff93f3aacf29de44dafbd58b792e94babff12f18a93bf85cc91bfbb",
    "core::cell::RefMut::{impl Destruct for RefMut<'b, T>[TraitClause0, TraitClause1]}::drop_glue":
        "5a200fc0a9371c74bf15e48fb382ebc0ae8d8748d63f1b82fdf38b9a1075f1cf",
    "core::cell::{impl DerefMut for RefMut<'_0, T>[TraitClause0, TraitClause1]}::deref_mut":
        "14606f9dc086bc7faa4e466835e6775219bf7a833285df2ca230de8231c2a460",
    HELPER: "b03e8c4a8b173e424242b998b7aaaacc36a6d9344554d3a2d723b15055e78476",
    HELPER_CLOSURE: "50068f0bfe095f74ffbdd572e80ec632903a77d078f0286e0d011ce54b36811a",
}
THEOREMS = [f"{NAME}.{name}" for name in (
    "access_releases", "access_contended", "busy_refill", "refill_error_releases", "call_settlement_releases",
    "run_preserves_borrow_counter",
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

    # Charon's root filter does not select inherent impl methods directly.
    with (directory / VM).open("ab") as entry:
        entry.write(b"\n" + WRAPPER)


def audit_bodies(text):
    bodies = {}
    for name, expected in REVIEWED_BODIES.items():
        marker = f"// Full name: {name}\n"
        body, close, _ = text.partition(marker)[2].partition("\n}\n")
        if not close or text.count(marker) != 1 or digest((body + close).encode()) != expected:
            raise ValueError(f"reviewed LLBC body changed: {name}")
        bodies[name] = body
    effects = {}
    for effect, body, expression in (
        ("unusedCounter", BORROW, r"\n        (-?\d+)isize => \{"),
        ("acquiredCounter", BORROW, r"\n    \(\*_\d+\) = const (-?\d+)isize\n"),
        ("dropDelta", DROP, r" wrap\.\+ const (-?\d+)isize\n"),
    ):
        matches = re.findall(expression, bodies[body])
        if len(matches) != 1:
            raise ValueError(f"expected one LLBC counter operation for {effect}")
        effects[effect] = int(matches[0])
    return effects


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
    llbc = output / "store.llbc"
    wrapper = "crate::vm::native_vm_store_borrow"
    with (output / "extraction.log").open("w") as log:
        subprocess.run([
            charon, "cargo", "--precise-drops", "--sysroot", "default", "--dest-file", llbc,
            "--start-from", wrapper, "--opaque", "crate", "--include", wrapper,
            "--include", "crate::vm::Vm", "--include", "crate::vm::_::metered_func_call",
            "--include", "core::cell", "--include", "core::ptr::non_null",
            "--include", "crate::host::error::_::try_borrow_mut_or_err",
            "--", "-p", "soroban-env-host", "--lib", "--locked",
        ], cwd=source, env={**os.environ, "GIT_REVISION": revision},
            stdout=log, stderr=subprocess.STDOUT, check=True)
    extraction = json.loads(llbc.read_bytes())
    if extraction["has_errors"]:
        raise ValueError("Charon recorded extraction errors")
    pretty = subprocess.check_output([
        charon, "pretty-print", "--include-safety", "--hide-storage-statements", llbc,
    ])
    (output / "store.llbc.txt").write_bytes(pretty)
    effects = audit_bodies(pretty.decode())

    proof = output / "proof"
    bridge = proof / "NativeDispatchX2/StoreBorrow.lean"
    generated = bridge.with_name("StoreBorrowSource.lean")
    bridge.parent.mkdir(parents=True)
    shutil.copyfile(ROOT / "examples/native-dispatch-x2/StoreBorrow.lean", bridge)
    generated.write_text(
        "-- Generated from the pinned Wasmi Store RefCell extraction.\n"
        "namespace NativeDispatchX2.StoreBorrowSource\n"
        + "".join(f"def {name} : Int := {value}\n" for name, value in effects.items())
        + "end NativeDispatchX2.StoreBorrowSource\n",
    )
    audits = [line.split()[1] for line in bridge.read_text().splitlines()
              if line.startswith("#audit_soroban_theorem ")]
    if audits != THEOREMS:
        raise ValueError("the Store borrow proof audits changed")
    subprocess.run(["lake", "build", "SorobanLean.ProofAudit"], cwd=ROOT, check=True)
    env = {**os.environ, "LEAN_PATH": str(proof)}
    for module in (generated, bridge):
        subprocess.run(
            ["lake", "env", "lean", f"--root={proof}", "-o", module.with_suffix(".olean"), module],
            cwd=ROOT, env=env, check=True,
        )

    report = output / "native-vm-store-borrow.json"
    report.write_text(json.dumps({
        "scope": "reviewed-pinned-llbc-normal-result-Store-RefCell-lifecycle",
        "host_revision": revision,
        "protocol": inventory["protocol"],
        "rust_toolchain": RUST_TOOLCHAIN,
        "charon_version": CHARON_VERSION,
        "targets": sorted(target["key"] for target in extraction["translated"]["target_information"]),
        "host_sources_sha256": HOST_SOURCES,
        "std_sources_sha256": STD_SOURCES,
        "reviewed_bodies_sha256": REVIEWED_BODIES,
        "llbc_sha256": digest(llbc.read_bytes()),
        "pretty_llbc_sha256": digest(pretty),
        "counter_effects": effects,
        "proof_sources_sha256": {module.relative_to(proof).as_posix(): digest(module.read_bytes())
                                 for module in (generated, bridge)},
        "checked_theorems": audits,
        "boundaries": [
            "Starts after export preflight with the live Vm Rc and its Wasmi Store RefCell.",
            "Uses live pointer and UnsafeCell projection laws for the same Store field and borrow counter.",
            "Refill, Wasmi execution, and settlement are supplied as result-returning Store operations.",
            "The proof models success and returned errors, excluding Rust unwind and final result conversion.",
            "RefCell contention is reported at its borrow site. Rust maps it to Context/InternalError.",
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
        parser.exit(1, f"native VM Store borrow audit failed: {error}\n")
