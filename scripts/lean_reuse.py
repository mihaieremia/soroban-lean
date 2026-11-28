"""Seed a new audit package from a trusted local checked build."""

from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess


def digest(path: Path) -> str:
    return sha256(path.read_bytes()).hexdigest()


def check_hash(package: Path, filename: str, expected: str) -> None:
    path = (package / filename).resolve()
    if not path.is_relative_to(package) or digest(path) != expected:
        raise ValueError(f"previous audit input hash differs: {filename}")


def checked_report(package: Path) -> dict:
    extraction_path = package / "extraction.json"
    report_path = extraction_path if extraction_path.is_file() else package / "wasm-proof.json"
    report = json.loads(report_path.read_text())
    reproduction = package / "source-reproduction.json"
    if reproduction.is_file():
        receipt = json.loads(reproduction.read_text())
        proof_link = receipt["lean_proof_report"]
        if proof_link["file"] != report_path.name:
            raise ValueError("previous SDK report refers to a different audit")
        check_hash(package, proof_link["file"], proof_link["sha256"])
        for entry in receipt["source_files"]:
            check_hash(package, entry["file"], entry["sha256"])
        for entry in receipt["artifacts"]:
            check_hash(package, entry["wasm_file"], entry["sha256"])

    if report_path == extraction_path:
        if not report["lean_build_checked"]:
            raise ValueError("previous extraction did not finish its Lean audit")
        bridge = report.get("wasm_bridge_proof")
        if bridge:
            if bridge["checked_theorems"] != bridge["requested_theorems"]:
                raise ValueError("previous source bridge audit is incomplete")
            check_hash(package, bridge["file"], bridge["sha256"])
        report = report.get("wasm_proof")
    if not report or not report["checked_theorems"] or report["checked_theorems"] != report["requested_theorems"]:
        raise ValueError("previous Wasm audit is incomplete")
    check_hash(package, report["proof_file"], report["proof_sha256"])
    for entry in [report["artifact"], *report.get("linked_artifacts", [])]:
        check_hash(package, entry["file"], entry["lean_sha256"])
        if "wasm_file" in entry:
            check_hash(package, entry["wasm_file"], entry["sha256"])
    return report


def seed_modules(output: Path, name: str, previous: Path) -> dict:
    result = {"seeded_modules": [], "changed_modules": [], "missing_modules": []}
    try:
        checked_report(previous)
        if digest(previous / "lean-toolchain") != digest(output / "lean-toolchain"):
            raise ValueError("Lean toolchain changed")
    except (OSError, TypeError, ValueError, KeyError, AttributeError) as error:
        result["reason"] = str(error)
        return result

    old_build = (previous / ".lake/build").resolve()
    if not old_build.is_relative_to(previous):
        result["reason"] = "previous Lean build directory is outside the audit package"
        return result
    for source in sorted((output / name).rglob("*.lean")):
        relative = source.relative_to(output)
        module = ".".join(relative.with_suffix("").parts)
        old_source = (previous / relative).resolve()
        if not old_source.is_relative_to(previous) or not old_source.is_file():
            result["changed_modules"].append(module)
            continue
        if digest(old_source) != digest(source):
            result["changed_modules"].append(module)
            continue

        old_inputs = old_build / "lib/lean" / relative.parent
        required = [old_inputs / f"{source.stem}.{ext}" for ext in ("olean", "trace")]
        if not all(path.is_file() and path.resolve().is_relative_to(old_build) for path in required):
            result["missing_modules"].append(module)
            continue

        for facet in ("lib/lean", "ir"):
            folder = old_build / facet / relative.parent
            destination = output / ".lake/build" / facet / relative.parent
            destination.mkdir(parents=True, exist_ok=True)
            for path in folder.glob(f"{source.stem}.*"):
                if path.is_file() and path.resolve().is_relative_to(old_build):
                    shutil.copyfile(path, destination / path.name)
        result["seeded_modules"].append(module)
    return result


def validate_reuse_path(output: Path, reuse: Path | None) -> None:
    if reuse is not None:
        previous = reuse.resolve()
        if previous == output or previous in output.parents or output in previous.parents:
            raise ValueError("previous audit and new output must be separate directories")


def build_package(output: Path, name: str, reuse: Path | None) -> dict | None:
    if reuse is None:
        subprocess.run(["lake", "build"], cwd=output, check=True)
        return None

    result = seed_modules(output, name, reuse.resolve())
    if result.get("reason"):
        print(f"Lean reuse skipped: {result['reason']}", flush=True)
    else:
        print(f"Seeded {len(result['seeded_modules'])} unchanged Lean modules", flush=True)

    # Recompute dependency traces, including the current SorobanLean and Aeneas
    # sources. The top-level audit module is outside the seeded directory.
    subprocess.run(["lake", "--rehash", "build"], cwd=output, check=True)
    return result
