#!/usr/bin/env python3
"""Check the x/2 dispatcher and exact artifact with both cells in one Wasmi Store Host."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

from test_native_dispatch_rc import EXAMPLE as RC_EXAMPLE, REVIEWED as RC_BODIES, THEOREMS as RC_THEOREMS
from test_native_dispatch_x2 import (
    ARTIFACT_THEOREM, BLOCK_ARTIFACT_THEOREM, DEPENDENCIES, LINKER, ROOT, THEOREMS as X2_THEOREMS,
    audit_composition, digest,
)


SOURCE = ROOT / "examples/native-dispatch-x2/SharedHost.lean"
NAME = "NativeDispatchX2.SharedHost"
THEOREMS = [f"{NAME}.{name}" for name in (
    "runShared_writeback", "observeShared_matches_receipts", "extracted_dispatcher_matches_shared_host",
)]
SHARED_ARTIFACT = f"{NAME}.fixture_shared_native_result"
BYTE_DEFINITION = "NativeDispatchX2.ArtifactBytes.bytes"


def verify_hash(path, expected):
    if digest(path) != expected:
        raise ValueError(f"audited input changed: {path}")


def check_x2(args, revision, output):
    report = args.x2 / "native-dispatch-x2.json"
    data = json.loads(report.read_bytes())
    required = {*X2_THEOREMS, ARTIFACT_THEOREM, BLOCK_ARTIFACT_THEOREM}
    if data["host_revision"] != revision or not required <= set(data["checked_theorems"]):
        raise ValueError("expected the pinned x/2 dispatcher and artifact challenge")
    reports = data["component_reports_sha256"]
    expected = {f"{name}/{component[1]}" for name, component in (DEPENDENCIES | {"linker": LINKER}).items()}
    expected.add("fuel/wasmi/native-wasmi-fuel.json")
    if reports.keys() != expected:
        raise ValueError("the x/2 evidence is missing a component report")
    for file, expected_hash in reports.items():
        verify_hash(args.x2 / file, expected_hash)

    artifact = data["artifact"]
    linker = json.loads((args.x2 / "linker" / LINKER[1]).read_bytes())
    if (artifact["definition"] != BYTE_DEFINITION or artifact["wasm_file"] != "contract.wasm" or
            artifact["sha256"] != linker["native_probe"]["fixture_sha256"]["valid.wasm"]):
        raise ValueError("expected the x/2 contract artifact")
    wasm = args.x2 / artifact["wasm_file"]
    verify_hash(wasm, artifact["sha256"])
    compiled_prefix = data["ledger_version_prefix"]
    if compiled_prefix["artifact_sha256"] != artifact["sha256"]:
        raise ValueError("the checked Wasmi lowering belongs to another artifact")
    compiled, compiled_artifact = audit_composition(args.x2, output, wasm.read_bytes(), compiled_prefix)
    if compiled != data["proof_sources_sha256"] or compiled_artifact["definition"] != BYTE_DEFINITION:
        raise ValueError("the current x/2 proof sources differ from the audited input")
    return report, wasm, compiled_artifact


def check_rc(args, revision):
    report = args.rc / "native-dispatch-rc.json"
    data = json.loads(report.read_bytes())
    if data["host_revision"] != revision or not set(RC_THEOREMS) <= set(data["checked_theorems"]):
        raise ValueError("expected the pinned Wasmi Caller and Soroban Host clone/drop audit")
    if data["reviewed_llbc_bodies_sha256"] != RC_BODIES:
        raise ValueError("the reviewed native clone/drop bodies differ from the audited input")
    bridge = RC_EXAMPLE / "Bridge.lean"
    pinned = args.rc / "proof/NativeDispatchRc/Pinned.lean"
    for file, key in ((bridge, "bridge_lean_sha256"), (pinned, "pinned_lean_sha256"),
                      (args.rc / "dispatch-rc.llbc", "llbc_sha256"),
                      (args.rc / "dispatch-rc.llbc.txt", "pretty_llbc_sha256")):
        verify_hash(file, data[key])
    return report, {"NativeDispatchRc/Pinned.lean": pinned, "NativeDispatchRc.lean": bridge}


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty evidence directory: {output}")
    args.x2 = args.x2.resolve()
    args.rc = args.rc.resolve()
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_bytes())
    revision = inventory["host_revision"]
    proof = output / "proof"
    expected_audits = [f"#audit_soroban_theorem {name}" for name in THEOREMS] + [
        f"#audit_soroban_artifact_theorem {SHARED_ARTIFACT} for {BYTE_DEFINITION}",
    ]
    if [line for line in SOURCE.read_text().splitlines() if line.startswith("#audit_soroban_")] != expected_audits:
        raise ValueError("the x/2 shared Host proof audits changed")
    rc_report, rc_modules = check_rc(args, revision)
    x2_report, wasm, artifact = check_x2(args, revision, proof)
    imports = [args.x2 / directory / ".lake/build/lib/lean" for directory in (
        "wire/proof", "wire/value-abi/proof", "errors/proof", "fuel/proof", "fuel/wasmi/proof",
        "charge/refcell/native-budget/proof", "dispatcher/proof", "fuel-error/proof", "linker/proof",
    )]
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(str(path) for path in (proof, *imports))}
    sources = rc_modules | {"NativeDispatchX2/SharedHost.lean": SOURCE}
    for relative, source in sources.items():
        destination = proof / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, destination)
        subprocess.run(["lake", "env", "lean", f"--root={proof}",
                        "-o", destination.with_suffix(".olean"), destination],
                       cwd=args.x2 / "ledger/ledger/proof", env=env, check=True)

    shutil.copyfile(wasm, output / "contract.wasm")
    destination = output / "native-dispatch-x2-shared-host.json"
    destination.write_text(json.dumps({
        "scope": "pinned-x/2-shared-Host-clone-dispatch-drop-and-wasm-correspondence",
        "protocol": inventory["protocol"],
        "host_revision": revision,
        "input_reports_sha256": {x2_report.name: digest(x2_report), rc_report.name: digest(rc_report)},
        "checked_theorems": [*THEOREMS, SHARED_ARTIFACT],
        "proof_source_sha256": digest(SOURCE),
        "artifact": {**artifact, "file": f"proof/{artifact['file']}", "wasm_file": "contract.wasm",
                     "theorem": SHARED_ARTIFACT},
        "boundaries": [
            "Wasmi Caller::data borrows the Store's Host field under the reviewed Rust field and lifetime laws",
            "valid live Rust NonNull<RcInner<_>> referents and UnsafeCell/RefCell field projection at the recorded locations",
            "Host Rc clone without overflow and ordinary nonfinal lexical drop across successful and HostError returns",
            "canonical U32 integrity and diagnostics-disabled error/trap handling from the composed x/2 audit",
            "enabled metering, idle initial budget and the Wasmi fuel already present at dispatcher entry for artifact agreement",
        ],
    }, indent=2) + "\n")
    print(destination)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--x2", type=Path, required=True, help="checked x/2 evidence with --check-fixture")
    parser.add_argument("--rc", type=Path, required=True, help="checked native dispatcher Rc evidence")
    parser.add_argument("--output", type=Path, required=True, help="empty evidence directory")
    try:
        check(parser.parse_args())
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native x/2 shared Host audit failed: {error}\n")
