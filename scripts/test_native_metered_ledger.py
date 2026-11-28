#!/usr/bin/env python3
"""Link the pinned native ledger getters to Lean's metered import dispatcher."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
LINKED = ROOT / "examples/native-ledger-metered/Linked.lean"
DISPATCH_SOURCE = "soroban-env-host/src/vm/dispatch.rs"
DISPATCH_SHA256 = "6814aed8a87857b728a4a0dcffd959df516bad781875fe874ecc035e232e0eae"
GETTERS = {
    "get_ledger_version": ("2", "version_metered"),
    "get_ledger_sequence": ("3", "sequence_metered"),
    "get_max_live_until_ledger": ("8", "max_live_until_metered"),
}


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty output directory: {output}")

    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_text())
    targets = {target["id"]: target for target in inventory["targets"]}
    for getter, (field, _) in GETTERS.items():
        entry = targets[f"host:{getter}"]
        if (entry["import"], entry["parameters"], entry["result"], entry["eligible"]) != (
            ["x", field], [], "U32Val", True
        ):
            raise ValueError(f"the inventory changed for {getter}")

    revision = inventory["host_revision"]
    dispatch = subprocess.check_output([
        "git", "-C", str(args.host.resolve()), "show", f"{revision}:{DISPATCH_SOURCE}",
    ])
    if sha256(dispatch).hexdigest() != DISPATCH_SHA256:
        raise ValueError("the pinned dispatcher source differs from the metered model's reference")

    ledger = output / "ledger"
    command = [
        sys.executable, str(ROOT / "scripts/test_native_ledger_context.py"),
        "--host", str(args.host.resolve()), "--output", str(ledger),
    ]
    for option in ("charon", "aeneas", "aeneas_library"):
        if (value := getattr(args, option)) is not None:
            command.extend((f"--{option.replace('_', '-')}", str(value.resolve())))
    subprocess.run(command, check=True)
    ledger_report = ledger / "native-ledger-context.json"
    ledger_bytes = ledger_report.read_bytes()
    ledger_evidence = json.loads(ledger_bytes)
    native = {
        "NativeLedgerContext.Bridge.version_guest_import",
        "NativeLedgerContext.Bridge.sequence_guest_import",
        "NativeLedgerContext.Bridge.max_live_until_guest_import",
    }
    if ledger_evidence["host_revision"] != revision or not native <= set(
        ledger_evidence["checked_theorems"]
    ):
        raise ValueError("the native getter checks are incomplete")

    subprocess.run(["lake", "env", "lean", str(LINKED)], cwd=ledger / "proof", check=True)
    report = {
        "scope": "pinned-native-getters-with-lean-metered-import-model",
        "host_revision": revision,
        "protocol": inventory["protocol"],
        "dispatcher_reference": {"file": DISPATCH_SOURCE, "sha256": DISPATCH_SHA256},
        "imports": {
            f"x/{field}": f"NativeLedgerMetered.{theorem}" for field, theorem in GETTERS.values()
        },
        "ledger_report": {
            "file": ledger_report.relative_to(output).as_posix(),
            "sha256": sha256(ledger_bytes).hexdigest(),
        },
        "linked_proof_sha256": sha256(LINKED.read_bytes()).hexdigest(),
        "boundaries": [
            "admitted protocol and disabled tracing for the ledger specialization",
            "Lean settlement, dispatch charge and refill projections",
            "native getter extraction interfaces recorded in the ledger report",
        ],
    }
    report_path = output / "native-metered-ledger.json"
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    print(report_path)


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
        parser.exit(1, f"native metered ledger audit failed: {error}\n")


if __name__ == "__main__":
    main()
