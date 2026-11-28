#!/usr/bin/env python3
"""Rebuild exact Soroban SDK Wasm and audit a supplied Lean proof."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from prove_wasm import linked_wasm_argument
from wasm_lean import DECLARATION, MODULE_NAME


ROOT = Path(__file__).resolve().parents[1]
BUILD = ["stellar", "contract", "build", "--locked", "--profile", "release"]


def wasm_filename(value: str) -> str:
    path = Path(value)
    if path.name != value or path.suffix != ".wasm":
        raise argparse.ArgumentTypeError("expected a Wasm output filename, such as vault.wasm")
    return value


def linked_filename(value: str) -> tuple[str, str]:
    module, path = linked_wasm_argument(value)
    return module, wasm_filename(str(path))


def read_sources(workspace: Path, entries: list[Path]) -> dict[str, bytes]:
    if not workspace.is_dir():
        raise ValueError(f"Cargo workspace does not exist: {workspace}")
    sources = {}
    for entry in [Path("Cargo.toml"), Path("Cargo.lock"), *entries]:
        if entry.is_absolute() or ".." in entry.parts or not entry.parts:
            raise ValueError(f"choose a source file or directory relative to the workspace: {entry}")
        path = workspace / entry
        if path.resolve() != path:
            raise ValueError(f"source path contains a symlink: {entry}")
        files = sorted(path.rglob("*")) if path.is_dir() else [path]
        for file in files:
            if file.resolve() != file:
                raise ValueError(f"source path contains a symlink: {file.relative_to(workspace)}")
            if file.is_dir():
                continue
            if not file.is_file():
                raise ValueError(f"source file does not exist or is not regular: {file.relative_to(workspace)}")
            sources[file.relative_to(workspace).as_posix()] = file.read_bytes()
    return sources


def write_snapshot(directory: Path, sources: dict[str, bytes]) -> None:
    for name, content in sources.items():
        path = directory / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(content)


def check_snapshot(directory: Path, sources: dict[str, bytes], operation: str) -> None:
    for name, content in sources.items():
        if (directory / name).read_bytes() != content:
            raise ValueError(f"{operation} changed an input file: {name}")


def build(directory: Path, sources: dict[str, bytes], env: dict[str, str], names: list[str]) -> list[Path]:
    workspace = directory / "workspace"
    write_snapshot(workspace, sources)
    artifacts = directory / "artifacts"
    subprocess.run(
        [*BUILD, "--out-dir", str(artifacts)],
        cwd=workspace,
        env={**env, "CARGO_TARGET_DIR": str(directory / "target")},
        check=True,
    )
    check_snapshot(workspace, sources, "build")

    paths = [artifacts / name for name in names]
    for path in paths:
        if not path.is_file():
            raise ValueError(f"Stellar build did not emit {path.name}")
    return paths


def collect_artifacts(output: Path, checked: dict, expected_wasm: list[bytes]) -> list[dict]:
    artifacts = [checked["artifact"], *checked.get("linked_artifacts", [])]
    retained = []
    for binary, artifact in zip(expected_wasm, artifacts, strict=True):
        if artifact["sha256"] != sha256(binary).hexdigest():
            raise ValueError(f"audited Wasm differs from the clean builds: {artifact['module']}")
        if "wasm_file" in artifact:
            if (output / artifact["wasm_file"]).read_bytes() != binary:
                raise ValueError(f"audited Wasm differs from the clean builds: {artifact['module']}")
        else:
            # The single-artifact audit embeds the Wasm only in the generated Lean file.
            wasm_file = Path(artifact["file"]).with_suffix(".wasm")
            (output / wasm_file).write_bytes(binary)
            artifact = {**artifact, "wasm_file": wasm_file.as_posix()}
        retained.append(artifact)
    return retained


def run_extraction(
    args: argparse.Namespace, scratch: Path, sources: dict[str, bytes],
    wasm: Path, proof: Path, bridge: bytes, output: Path,
) -> None:
    workspace = scratch / "extraction-workspace"
    write_snapshot(workspace, sources)
    bridge_file = scratch / "WasmBridge.lean"
    bridge_file.write_bytes(bridge)
    command = [
        sys.executable, str(ROOT / "scripts/extract.py"),
        "--manifest", str(workspace / args.extract_manifest),
        "--output", str(output), "--name", args.name, "--cargo-arg=--locked",
        "--wasm", str(wasm), "--wasm-proof", str(proof),
        "--wasm-bridge", str(bridge_file), "--check",
    ]
    if args.aeneas_home:
        command.extend(["--aeneas-home", str(args.aeneas_home)])
    for root in args.rust_root:
        command.extend(["--root", root])
    for theorem in args.theorem:
        command.extend(["--wasm-theorem", theorem])
    for theorem in args.wasm_bridge_theorem:
        command.extend(["--wasm-bridge-theorem", theorem])
    env = {
        **os.environ,
        "RUSTC_WRAPPER": "",
        "RUSTC_WORKSPACE_WRAPPER": "",
        "CARGO_TARGET_DIR": str(scratch / "extraction-target"),
    }
    subprocess.run(command, env=env, check=True)
    check_snapshot(workspace, sources, "extraction")


def check_extraction(
    args: argparse.Namespace, report: dict, output: Path, sources: dict[str, bytes],
    bridge_source: bytes, wasm: bytes,
) -> dict:
    if not report["lean_build_checked"]:
        raise ValueError("Lean did not check the extraction package")
    manifest = args.extract_manifest
    if report["manifest_sha256"] != sha256(sources[manifest.as_posix()]).hexdigest():
        raise ValueError("extracted manifest differs from the captured workspace manifest")
    lock = sources.get((manifest.parent / "Cargo.lock").as_posix())
    if report["cargo_lock_sha256"] != (sha256(lock).hexdigest() if lock is not None else None):
        raise ValueError("extracted lockfile differs from the captured lockfile")
    for name, digest in report["translated_local_sources_sha256"].items():
        source = sources.get((manifest.parent / name).as_posix())
        if source is None or sha256(source).hexdigest() != digest:
            raise ValueError(f"translated Rust file differs from the captured workspace: {name}")
    if report["wasm_sha256"] != sha256(wasm).hexdigest():
        raise ValueError("extraction audited a different Wasm artifact")

    bridge = report["wasm_bridge_proof"]
    if bridge["checked_theorems"] != args.wasm_bridge_theorem:
        raise ValueError("Lean audit results differ from the requested source-to-Wasm theorems")
    if bridge["artifact"] != report["wasm_proof"]["artifact"]["definition"]:
        raise ValueError("source-to-Wasm bridge refers to a different artifact definition")
    if (bridge["sha256"] != sha256(bridge_source).hexdigest()
            or (output / bridge["file"]).read_bytes() != bridge_source):
        raise ValueError("audited source-to-Wasm proof differs from the captured proof source")
    return {"manifest": manifest.as_posix(), **bridge}


def prove(args: argparse.Namespace) -> None:
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty output directory: {output}")

    sources = read_sources(args.workspace.resolve(), args.source)
    proof = args.proof.read_bytes()
    bridge_source = args.wasm_bridge.read_bytes() if args.wasm_bridge else None
    if bridge_source is not None and (
        args.extract_manifest.name != "Cargo.toml" or args.extract_manifest.as_posix() not in sources
    ):
        raise ValueError("--extract-manifest must name a captured workspace Cargo.toml")
    env = {
        **os.environ,
        "RUSTUP_TOOLCHAIN": args.rust_toolchain,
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

    names = [args.artifact, *(name for _, name in args.linked_artifact)]
    with tempfile.TemporaryDirectory(prefix="soroban-sdk-proof-") as scratch:
        workspace = Path(scratch)
        first = build(workspace / "first", sources, env, names)
        second = build(workspace / "second", sources, env, names)
        expected_wasm = [path.read_bytes() for path in first]
        for binary, rebuilt in zip(expected_wasm, second, strict=True):
            if binary != rebuilt.read_bytes():
                raise ValueError(f"clean builds differ for {rebuilt.name}")

        proof_snapshot = workspace / "WasmProof.lean"
        proof_snapshot.write_bytes(proof)
        if bridge_source is not None:
            run_extraction(args, workspace, sources, first[0], proof_snapshot, bridge_source, output)
            report_path = output / "extraction.json"
        else:
            command = [
                sys.executable, str(ROOT / "scripts/prove_wasm.py"),
                "--wasm", str(first[0]), "--output", str(output),
                "--name", args.name, "--proof", str(proof_snapshot),
            ]
            for (module, _), path in zip(args.linked_artifact, first[1:], strict=True):
                command.extend(["--linked-wasm", f"{module}={path}"])
            for theorem in args.theorem:
                command.extend(["--theorem", theorem])
            subprocess.run(command, check=True)
            report_path = output / "wasm-proof.json"

    proof_report = report_path.read_bytes()
    checked = json.loads(proof_report)
    bridge_report = None
    if bridge_source is not None:
        bridge_report = check_extraction(args, checked, output, sources, bridge_source, expected_wasm[0])
        checked = checked["wasm_proof"]
    if checked["checked_theorems"] != args.theorem:
        raise ValueError("Lean audit results differ from the requested theorems")
    proof_hash = sha256(proof).hexdigest()
    if checked["proof_sha256"] != proof_hash or (output / checked["proof_file"]).read_bytes() != proof:
        raise ValueError("audited Lean proof differs from the captured proof source")
    artifacts = collect_artifacts(output, checked, expected_wasm)

    write_snapshot(output / "source", sources)
    reproduction = {
        "scope": "reproduced-locked-sdk-build",
        "toolchains": toolchains,
        "build": {
            "command": BUILD,
            "rust_toolchain": args.rust_toolchain,
            "clean_builds": 2,
            "wasm_outputs": names,
        },
        "source_files": [
            {"file": f"source/{name}", "sha256": sha256(content).hexdigest()}
            for name, content in sources.items()
        ],
        "proof_source": {"file": checked["proof_file"], "sha256": proof_hash},
        "artifacts": artifacts,
        "lean_proof_report": {"file": report_path.name, "sha256": sha256(proof_report).hexdigest()},
    }
    if bridge_report is not None:
        reproduction["source_wasm_bridge"] = bridge_report
    reproduction_path = output / "source-reproduction.json"
    reproduction_path.write_text(json.dumps(reproduction, indent=2) + "\n")
    print(reproduction_path)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workspace", type=Path, required=True, help="directory with Cargo.toml and Cargo.lock")
    parser.add_argument("--source", type=Path, action="append", required=True,
                        help="workspace-relative source file or directory, repeatable")
    parser.add_argument("--rust-toolchain", required=True, help="installed rustup toolchain")
    parser.add_argument("--artifact", type=wasm_filename, required=True, help="primary Wasm output filename")
    parser.add_argument("--linked-artifact", type=linked_filename, action="append", default=[],
                        metavar="MODULE=FILENAME", help="additional Wasm output, repeatable in proof order")
    parser.add_argument("--output", type=Path, required=True, help="empty destination for the proof and reports")
    parser.add_argument("--name", required=True, help="Lean package name")
    parser.add_argument("--proof", type=Path, required=True, help="Lean source to audit")
    parser.add_argument("--theorem", required=True, action="append", help="fully qualified theorem name, repeatable")
    parser.add_argument("--rust-root", action="append", default=[],
                        help="local Rust item for Charon to translate, repeatable")
    parser.add_argument("--extract-manifest", type=Path,
                        help="captured crate Cargo.toml relative to the workspace (default: Cargo.toml)")
    parser.add_argument("--aeneas-home", type=Path, help="unpacked Charon and Aeneas release")
    parser.add_argument("--wasm-bridge", type=Path, help="Lean proof relating extracted Rust to Wasm")
    parser.add_argument("--wasm-bridge-theorem", action="append", default=[],
                        help="fully qualified source-to-Wasm theorem name, repeatable")
    args = parser.parse_args()
    if not MODULE_NAME.fullmatch(args.name):
        parser.error("--name must be a single capitalized Lean module identifier")
    if not all(DECLARATION.fullmatch(name) for name in args.theorem):
        parser.error("--theorem requires fully qualified Lean identifiers")
    extraction_options = (
        args.rust_root, args.wasm_bridge, args.wasm_bridge_theorem, args.extract_manifest, args.aeneas_home,
    )
    if any(extraction_options) and not (args.rust_root and args.wasm_bridge and args.wasm_bridge_theorem):
        parser.error("source-to-Wasm audit requires --rust-root, --wasm-bridge, and --wasm-bridge-theorem")
    if args.wasm_bridge and args.linked_artifact:
        parser.error("source-to-Wasm audit accepts one Wasm artifact")
    if not all(DECLARATION.fullmatch(name) for name in args.wasm_bridge_theorem):
        parser.error("--wasm-bridge-theorem requires fully qualified Lean identifiers")
    args.extract_manifest = args.extract_manifest or Path("Cargo.toml")
    modules = [module.casefold() for module, _ in args.linked_artifact]
    if len(set(["artifact", "wasmproof", *modules])) != len(modules) + 2:
        parser.error("--linked-artifact requires distinct, non-reserved Lean module names")
    try:
        prove(args)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
