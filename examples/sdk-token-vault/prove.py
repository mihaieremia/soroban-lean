#!/usr/bin/env python3
"""Reproduce the SDK vault and token Wasm and run their linked Lean audit."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


FIXTURE = Path(__file__).resolve().parent
ROOT = FIXTURE.parents[1]
RUST = "1.95.0"
BUILD = ["stellar", "contract", "build", "--locked", "--profile", "release"]
SOURCE_FILES = (
    "Cargo.toml",
    "Cargo.lock",
    "token/Cargo.toml",
    "token/src/lib.rs",
    "vault/Cargo.toml",
    "vault/src/lib.rs",
    "WasmProof.lean",
)
WASM_FILES = ("proof_sdk_vault.wasm", "proof_sdk_token.wasm")
THEOREMS = ["SdkTokenVault.deposit_and_rollback", "SdkTokenVault.deposit_amounts"]


def write_snapshot(directory: Path, sources: dict[str, bytes]) -> None:
    for name, content in sources.items():
        path = directory / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(content)


def build(directory: Path, sources: dict[str, bytes], env: dict[str, str]) -> list[Path]:
    write_snapshot(directory, sources)
    artifacts = directory / "artifacts"
    subprocess.run(
        [*BUILD, "--out-dir", str(artifacts)],
        cwd=directory,
        env={**env, "CARGO_TARGET_DIR": str(directory / "target")},
        check=True,
    )
    for name, content in sources.items():
        if (directory / name).read_bytes() != content:
            raise ValueError(f"build changed an input file: {name}")
    return [artifacts / name for name in WASM_FILES]


def prove(output: Path) -> None:
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty output directory: {output}")

    sources = {name: (FIXTURE / name).read_bytes() for name in SOURCE_FILES}
    env = {
        **os.environ,
        "RUSTUP_TOOLCHAIN": RUST,
        "RUSTC_WRAPPER": "",
        "RUSTC_WORKSPACE_WRAPPER": "",
    }
    rustc = subprocess.check_output(["rustup", "which", "rustc"], env=env, text=True).strip()
    env["RUSTC"] = rustc
    toolchains = {
        name: subprocess.check_output(command, env=env, text=True).strip()
        for name, command in (
            ("stellar", ["stellar", "--version"]),
            ("rustc", [rustc, "-Vv"]),
            ("cargo", ["cargo", "--version"]),
        )
    }

    with tempfile.TemporaryDirectory(prefix="soroban-sdk-vault-") as scratch:
        workspace = Path(scratch)
        first = build(workspace / "first", sources, env)
        second = build(workspace / "second", sources, env)
        expected_wasm = [path.read_bytes() for path in first]
        for binary, rebuilt in zip(expected_wasm, second, strict=True):
            if binary != rebuilt.read_bytes():
                raise ValueError(f"clean builds differ for {rebuilt.name}")

        vault, token = first
        subprocess.run(
            [
                sys.executable, str(ROOT / "scripts/prove_wasm.py"),
                "--wasm", str(vault), "--linked-wasm", f"Token={token}",
                "--output", str(output), "--name", "SdkTokenVault",
                "--proof", str(workspace / "first/WasmProof.lean"),
                "--theorem", THEOREMS[0], "--theorem", THEOREMS[1],
            ],
            check=True,
        )

    report_path = output / "wasm-proof.json"
    proof_report = report_path.read_bytes()
    checked = json.loads(proof_report)
    if checked["checked_theorems"] != THEOREMS:
        raise ValueError("Lean audit did not check both SDK fixture theorems")
    if checked["proof_sha256"] != sha256(sources["WasmProof.lean"]).hexdigest():
        raise ValueError("Lean audit did not use the captured proof source")

    artifacts = [checked["artifact"], *checked["linked_artifacts"]]
    for binary, artifact in zip(expected_wasm, artifacts, strict=True):
        audited = (output / artifact["wasm_file"]).read_bytes()
        if audited != binary or artifact["sha256"] != sha256(binary).hexdigest():
            raise ValueError(f"audited Wasm differs from the clean builds: {artifact['module']}")

    write_snapshot(output / "source", sources)
    reproduction = {
        "scope": "reproduced-locked-sdk-build",
        "toolchains": toolchains,
        "build": {"command": BUILD, "target": "wasm32v1-none", "clean_builds": 2},
        "source_files": [
            {"file": f"source/{name}", "sha256": sha256(content).hexdigest()}
            for name, content in sources.items()
        ],
        "artifacts": artifacts,
        "lean_proof_report": {"file": report_path.name, "sha256": sha256(proof_report).hexdigest()},
    }
    reproduction_path = output / "source-reproduction.json"
    reproduction_path.write_text(json.dumps(reproduction, indent=2) + "\n")
    print(reproduction_path)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    try:
        prove(args.output.resolve())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
