#!/usr/bin/env python3
"""Build and audit a Lean proof for exact Soroban Wasm bytes."""

import argparse
import json
from pathlib import Path
import shutil
import subprocess

from wasm_lean import DECLARATION, MODULE_NAME, install_wasm_proof


ROOT = Path(__file__).resolve().parents[1]


def prove(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty output directory: {output}")
    wasm = args.wasm.read_bytes()
    report, imports, audits = install_wasm_proof(
        wasm, output, args.name, args.proof, args.theorem
    )
    (output / "lakefile.toml").write_text(
        f'name = "wasm_artifact_proof"\ndefaultTargets = ["{args.name}"]\n\n'
        f'[[lean_lib]]\nname = "{args.name}"\n\n'
        '[[require]]\nname = "soroban_lean"\n'
        f'path = {json.dumps(str(ROOT))}\n'
    )
    shutil.copyfile(ROOT / "lean-toolchain", output / "lean-toolchain")
    (output / f"{args.name}.lean").write_text(
        "\n".join(["import SorobanLean.ProofAudit", *imports, "", *audits, ""])
    )
    report_path = output / "wasm-proof.json"
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    subprocess.run(["lake", "build"], cwd=output, check=True)
    report["checked_theorems"] = args.theorem
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    print(report_path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wasm", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--name", required=True)
    parser.add_argument("--proof", type=Path, required=True)
    parser.add_argument("--theorem", required=True, action="append")
    args = parser.parse_args()
    if not MODULE_NAME.fullmatch(args.name):
        parser.error("--name must be a single capitalized Lean module name")
    if not all(DECLARATION.fullmatch(name) for name in args.theorem):
        parser.error("--theorem requires fully qualified Lean identifiers")
    try:
        prove(args)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
