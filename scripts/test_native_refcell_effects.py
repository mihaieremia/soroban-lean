#!/usr/bin/env python3
"""Audit source-pinned LLBC RefCell lifecycles for a charge and the fuel query."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess

from extract import executable
from test_native_budget import OPAQUE_ITEMS, check as check_native_budget, digest


ROOT = Path(__file__).resolve().parents[1]
CHARON_VERSION = "0.1.315 (454586e9b770231e66d2062993e632dfc06463e2)"
RUST_TOOLCHAIN = "nightly-2026-09-17"
STD_SOURCES = {
    "core/src/cell.rs": "6669419d2bccdb1b364481c08583ff2fc9e48d00a6a2cccd8bc8bbf51c8d8329",
    "core/src/ptr/non_null.rs": "7e9d25db28609d885f527f6bdb26d9a6d49679c618a55c0836c4b64f5490c5b3",
    "alloc/src/rc.rs": "3b4a85f627a7e5bf75f6dcc6720f48d5d22961e0ec3634b925a4c267d0aad8f7",
}
BORROW = "core::cell::{RefCell<T>}::try_borrow_mut"
DROP = "core::cell::{impl Drop for BorrowRefMut<'_0>}::drop"
HOST_HELPER = "soroban_env_host::host::error::{impl TryBorrowOrErr<T> for RefCell<T>}::try_borrow_mut_or_err"
HOST_CLOSURE = (
    HOST_HELPER + "::{impl FnOnce<(BorrowMutError,), soroban_env_common::error::Error> for "
    "impl_TryBorrowOrErr_for_RefCell::try_borrow_mut_or_err::{closure}<T>}::call_once"
)
OUTER = "soroban_env_host::budget::{Budget}::bulk_charge"
OUTER_FUEL = "soroban_env_host::budget::{Budget}::get_wasmi_fuel_remaining"
RC_DROP = "alloc::rc::{impl core::ops::drop::Drop for _}::drop"
# These whole bodies include the guard's pointer origin and normal-path drop order.
REVIEWED_BODIES = {
    BORROW: "4fb30855a29c6e1c41ee5da6d058b4772e18e7fac9762c6936c59d0e46c9f12a",
    DROP: "fc5673b36b52563c61ece73feb359bef1ade94c4631efa97fa69a9c0fa45324d",
    "core::cell::BorrowRefMut::{impl Destruct for BorrowRefMut<'b>}::drop_glue":
        "60a354df2ff93f3aacf29de44dafbd58b792e94babff12f18a93bf85cc91bfbb",
    "core::cell::RefMut::{impl Destruct for RefMut<'b, T>}::drop_glue":
        "0948171dc76ec29f79451a7059cd8bd278b12053679ed0b4500897927703933c",
    "core::cell::{impl DerefMut<T> for RefMut<'_0, T>}::deref_mut":
        "fa1a4a2f8d1fbc213e5ea3d2bf0ab82d6789691eeb82e2f66e21170ac05a0af6",
    "core::cell::{impl Deref<T> for RefMut<'_0, T>}::deref":
        "bf394e3ca1b520b0917d0f16e25b225464b09e62e534f1bf9d699ac20f9f5954",
    "alloc::rc::{impl Deref<T> for Rc<T>}::deref":
        "4005da70635ddd9df49f0e3e2e88d8fae090c3b86516840fd9843c0cb4476457",
    HOST_HELPER: "0fde736713c1745a0c8369656b1d89c3034056490aa14170f5ca1be93584aee4",
    HOST_CLOSURE: "f39d541417c7c2188d9e4342406723d82bb5f535d2a6b28b6200acf25bd2ee5f",
    OUTER: "c5364df6b7357da1e7f87105b4d353b3e8bb1df2dbebc7cb519220bf67942a5a",
    OUTER_FUEL: "6a4ab2caeca007359dbd02937fcd29aa82f40ee1e53d4398a1401e5e0d2808fd",
}
THEOREMS = [
    f"NativeBudget.RefCellEffects.{name}"
    for name in (
        "run_matches_cell_transition",
        "run_matches_native_result",
        "contention_skips_charge_and_drop",
        "charge_writes_payload_before_guard_drop",
        "readFuel_matches_native_and_preserves_cell",
    )
]


def read_bodies(llbc_text):
    bodies = {}
    for name, expected in REVIEWED_BODIES.items():
        # Charon prints the fully qualified name on this declaration itself.
        marker = f"fn {name}<'_0>" if name == OUTER_FUEL else f"// Full name: {name}\n"
        text = llbc_text.partition(marker)[2]
        body, close, _ = text.partition("\n}\n")
        body += close
        if name == OUTER_FUEL:
            body = marker + body
        if not close or llbc_text.count(marker) != 1 or digest(body.encode()) != expected:
            raise ValueError(f"reviewed LLBC body drifted: {name}")
        bodies[name] = body
    return bodies


def read_counter_effects(bodies):
    patterns = {
        "unusedCounter": (BORROW, r"\n        (-?\d+)isize => \{"),
        "acquiredCounter": (BORROW, r"\n    \(\*_\d+\) = const (-?\d+)isize\n"),
        "dropDelta": (DROP, r" wrap\.\+ const (-?\d+)isize\n"),
    }
    effects = {}
    for effect, (name, pattern) in patterns.items():
        matches = re.findall(pattern, bodies[name])
        if len(matches) != 1:
            raise ValueError(f"expected one counter operation in {name}")
        effects[effect] = int(matches[0])
    return effects


def check_effects(args, output, budget):
    """Build the RefCell receipt proof on the same freshly audited budget library."""
    charon, aeneas = executable(args.charon, "charon"), executable(args.aeneas, "aeneas")
    if subprocess.check_output([charon, "version"], text=True).strip() != CHARON_VERSION:
        raise ValueError(f"use Charon {CHARON_VERSION}")
    if subprocess.check_output([charon, "toolchain-version"], text=True).strip() != RUST_TOOLCHAIN:
        raise ValueError(f"use Rust {RUST_TOOLCHAIN}")
    sysroot = Path(subprocess.check_output([charon, "toolchain-path"], text=True).strip())
    for source, expected in STD_SOURCES.items():
        if digest((sysroot / "lib/rustlib/src/rust/library" / source).read_bytes()) != expected:
            raise ValueError(f"unexpected Rust std source hash: {source}")

    output.mkdir(parents=True, exist_ok=True)
    budget_report = json.loads((budget / "native-budget.json").read_text())
    revision = budget_report["host_revision"]
    command = [
        str(charon), "cargo", "--preset=aeneas", "--precise-drops", "--sysroot", "default",
        "--dest-file", str(output / "refcell.llbc"), "--start-from", "crate::budget::native_budget_bulk_charge",
        "--start-from", "crate::budget::native_budget_outer_fuel",
    ]
    for item in ("core::cell", "core::ptr::non_null", "alloc::rc"):
        command.extend(("--include", item))
    # The proof follows an already-live referent. Rc/Weak allocation drops
    # occur outside this path. RefMut's own destructor remains transparent.
    opaque_items = (*OPAQUE_ITEMS, RC_DROP)
    for item in opaque_items:
        command.extend(("--opaque", item))
    command.extend(("--", "-p", "soroban-env-host", "--lib", "--locked"))
    # Precise drops uses a different sysroot from the budget extraction.
    # Compile into a separate Cargo target so its std metadata cannot be reused.
    env = {**os.environ, "GIT_REVISION": revision, "CARGO_TARGET_DIR": str(output / "refcell-target")}
    with (output / "charon-extraction.log").open("w") as log:
        subprocess.run(command, cwd=budget / "source", check=True, env=env,
                       stdout=log, stderr=subprocess.STDOUT)

    llbc = output / "refcell.llbc"
    if json.loads(llbc.read_bytes())["has_errors"]:
        raise ValueError("Charon reported errors in the RefCell LLBC")
    llbc_text = subprocess.check_output(
        [charon, "pretty-print", "--include-safety", "--hide-storage-statements", llbc], text=True,
    )
    (output / "refcell.llbc.txt").write_text(llbc_text)
    effects = read_counter_effects(read_bodies(llbc_text))
    with (output / "aeneas-direct.log").open("w") as log:
        direct = subprocess.run(
            [aeneas, "-backend", "lean", "-eval-drops", "-dest", output / "direct", "-abort-on-error", llbc],
            stdout=log, stderr=subprocess.STDOUT, check=False,
        )

    proof = budget / "proof"
    generated = proof / "NativeBudget/RefCellMir.lean"
    generated.write_text(
        "-- Generated after auditing refcell.llbc.txt.\nnamespace NativeBudget.RefCellMir\n\n"
        + "".join(f"def {name} : Int := {value}\n" for name, value in effects.items())
        + "\nend NativeBudget.RefCellMir\n"
    )
    bridge = proof / "NativeBudget/RefCellEffects.lean"
    bridge.write_bytes((ROOT / "examples/native-budget/RefCellEffects.lean").read_bytes())
    target = proof / "NativeBudget.lean"
    target.write_text("import NativeBudget.RefCellEffects\n" + target.read_text() +
                      "".join(f"#audit_soroban_theorem {theorem}\n" for theorem in THEOREMS))
    subprocess.run(["lake", "build"], cwd=proof, check=True)

    report = {
        "scope": "reviewed-llbc-normal-path-effect-interpretation",
        "host_revision": revision,
        "protocol": budget_report["protocol"],
        "rust_toolchain": RUST_TOOLCHAIN,
        "charon_version": CHARON_VERSION,
        "opaque_items": opaque_items,
        "std_sources_sha256": STD_SOURCES,
        "reviewed_bodies_sha256": REVIEWED_BODIES,
        "llbc_sha256": digest(llbc.read_bytes()),
        "pretty_llbc_sha256": digest(llbc_text.encode()),
        "counter_effects": effects,
        "aeneas_direct_exit_status": direct.returncode,
        "bridge_sha256": digest(bridge.read_bytes()),
        "generated_lean_sha256": digest(generated.read_bytes()),
        "assumptions": ["live Rc referent", "Rust raw-pointer and UnsafeCell projection laws", "normal return"],
        "checked_theorems": THEOREMS,
        "budget_report": os.path.relpath(budget / "native-budget.json", output),
    }
    evidence = output / "refcell-effects.json"
    evidence.write_text(json.dumps(report, indent=2) + "\n")
    print(evidence)


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty output directory: {output}")
    budget = output / "native-budget"
    check_native_budget(argparse.Namespace(**{**vars(args), "output": budget}))
    check_effects(args, output, budget)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--protocol", type=int, choices=(28, 30), default=30)
    for name in ("host", "output", "charon", "aeneas", "aeneas-library"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    args = parser.parse_args()
    try:
        check(args)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native RefCell effects check failed: {error}\n")


if __name__ == "__main__":
    main()
