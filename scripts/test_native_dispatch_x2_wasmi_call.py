#!/usr/bin/env python3
"""Compose the audited direct Wasmi Call path and x/2 shared Host dispatcher."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from test_native_dispatch_x2_shared_host import ROOT, digest


SOURCE = ROOT / "examples/native-dispatch-x2/WasmiCall.lean"
THEOREMS = [f"NativeDispatchX2.WasmiCall.{name}" for name in (
    "unpack_pack_store", "dispatch_receipt", "linked_x2_call",
)]


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty evidence directory: {output}")
    expected = [f"#audit_soroban_theorem {name}" for name in THEOREMS]
    actual = [line for line in SOURCE.read_text().splitlines() if line.startswith("#audit_soroban_")]
    if actual != expected:
        raise ValueError("the Wasmi x/2 theorem audit list changed")

    x2 = args.x2.resolve()
    shared = output / "shared-host"
    native = output / "wasmi-call"
    subprocess.run([
        sys.executable, str(ROOT / "scripts/test_native_dispatch_x2_shared_host.py"),
        "--x2", str(x2), "--rc", str(args.rc.resolve()), "--output", str(shared),
    ], check=True)
    subprocess.run([
        sys.executable, str(ROOT / "scripts/test_native_wasmi_host_call.py"),
        "--host", str(args.host.resolve()), "--engine", str(args.engine.resolve()),
        "--crate", str(args.crate.resolve()), "--output", str(native),
    ], check=True)

    proof = output / "proof"
    shutil.copytree(shared / "proof", proof)
    target = proof / "NativeDispatchX2/WasmiCall.lean"
    shutil.copyfile(SOURCE, target)
    imports = [x2 / directory / ".lake/build/lib/lean" for directory in (
        "wire/proof", "wire/value-abi/proof", "errors/proof", "fuel/proof", "fuel/wasmi/proof",
        "charge/refcell/native-budget/proof", "dispatcher/proof", "fuel-error/proof", "linker/proof",
    )]
    lean_path = (proof, native / "proof", *imports)
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(str(path) for path in lean_path)}
    subprocess.run([
        "lake", "env", "lean", f"--root={proof}", "-o", str(target.with_suffix(".olean")), str(target),
    ], cwd=x2 / "ledger/ledger/proof", env=env, check=True)

    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_bytes())
    reports = (shared / "native-dispatch-x2-shared-host.json", native / "native-wasmi-host-call.json")
    destination = output / "native-dispatch-x2-wasmi-call.json"
    destination.write_text(json.dumps({
        "scope": "pinned-x/2-typed-Wasmi-call-composed-with-shared-Host-dispatch",
        "protocol": inventory["protocol"],
        "host_revision": inventory["host_revision"],
        "input_reports_sha256": {str(report.relative_to(output)): digest(report) for report in reports},
        "proof_source_sha256": digest(target),
        "checked_theorems": THEOREMS,
        "boundaries": [
            "The proof starts after native fuel admission at a bounded Call word and needs a matching Wasm instruction and successor.",
            "Wasmi store, instance, function and trampoline lookup are supplied at the linked call site.",
            "The typed callback is the shared-Host dispatcher adapter; the proof derives its reply and complete projected store effects.",
            "The call and value stacks have room, and the shared Host has live locations, clone room, enabled metering and an idle budget cell.",
            "The VM preserves its modeled memory snapshot. Native heap correspondence and pointer safety remain premises of the machine boundary.",
            "The proof ends at the saved successor or the host trap. Export return and final settlement require separate proofs.",
        ],
    }, indent=2) + "\n")
    print(destination)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--x2", type=Path, required=True, help="checked linked x/2 evidence")
    parser.add_argument("--rc", type=Path, required=True, help="checked native dispatcher Rc evidence")
    parser.add_argument("--host", type=Path, required=True)
    parser.add_argument("--engine", type=Path, required=True, help="pinned soroban-wasmi .crate archive")
    parser.add_argument("--crate", type=Path, required=True, help="pinned wasmi_core .crate archive")
    parser.add_argument("--output", type=Path, required=True, help="empty evidence directory")
    try:
        check(parser.parse_args())
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native Wasmi x/2 call audit failed: {error}\n")
