#!/usr/bin/env python3
"""Check final native x/2 settlement against the complete Lean budget model."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

import test_native_x2_final_settlement as settlement


ROOT = settlement.ROOT
NAME = "NativeDispatchX2.FinalSettlementModel"
EXAMPLE = ROOT / "examples/native-dispatch-x2/FinalSettlementModel.lean"
THEOREMS = [f"{NAME}.{name}" for name in (
    "export_reply_matches", "meter_error_word_matches", "rejected_settlement_overrides",
    "finish_matches_settleWasmiFuel", "observe_finish_matches",
)]


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty evidence directory: {output}")
    audits = [line.removeprefix("#audit_soroban_theorem ") for line in EXAMPLE.read_text().splitlines()
              if line.startswith("#audit_soroban_theorem ")]
    if audits != THEOREMS:
        raise ValueError("the modeled settlement proof audits changed")

    dispatch = args.dispatch_evidence.resolve()
    components = output / "settlement"
    settlement.check(argparse.Namespace(dispatch_evidence=dispatch, export_evidence=args.export_evidence,
                                       output=components))
    base_report = components / "native-x2-final-settlement.json"
    base = json.loads(base_report.read_text())
    composition = components / "composition"
    source = composition / f"{NAME.replace('.', '/')}.lean"
    shutil.copyfile(EXAMPLE, source)
    imports = [composition, *(dispatch / path / ".lake/build/lib/lean"
                              for path in settlement.PROOF_DEPENDENCIES)]
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, imports))}
    subprocess.run(
        ["lake", "env", "lean", f"--root={composition}", "-o", source.with_suffix(".olean"), source],
        cwd=dispatch / "ledger/ledger/proof", env=env, check=True,
    )
    report = output / "native-x2-settlement-model.json"
    report.write_text(json.dumps({
        "scope": "pinned-final-native-export-settlement-agrees-with-complete-lean-meter",
        "host_revision": base["host_revision"],
        "protocol": base["protocol"],
        "component_reports_sha256": {base_report.relative_to(output).as_posix(): settlement.digest(base_report)},
        "proof_source_sha256": settlement.digest(source),
        "checked_theorems": audits,
        "boundaries": [
            "The theorem starts on the terminal caller and budget cell with metering enabled and an idle borrow flag",
            "The incoming completion has already been classified and the final reply is observed as an encoded word",
            "The complete meter and fuel counters are observed alongside the preserved schedule and released borrow flag",
        ],
    }, indent=2) + "\n")
    print(report)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("dispatch-evidence", "export-evidence", "output"):
        parser.add_argument(f"--{name}", required=True, type=Path)
    try:
        check(parser.parse_args())
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native x/2 modeled settlement audit failed: {error}\n")


if __name__ == "__main__":
    main()
