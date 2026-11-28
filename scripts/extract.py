#!/usr/bin/env python3
"""Extract selected functions from a Soroban Rust crate to an auditable Lean package."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
AENEAS_TAG = "nightly-2026.11.12-0d21a9e"
MODULE_NAME = re.compile(r"[A-Z][A-Za-z_0-9]*")
DECLARATION = re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)+")
EXTERNAL_SUFFIX = "_Template.lean"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def executable(path, name):
    value = str(path.resolve()) if path else shutil.which(name)
    if not value or not Path(value).is_file():
        raise ValueError(f"{name} is required, provide --{name} or add it to PATH")
    return value


def run(command, cwd):
    subprocess.run([str(item) for item in command], cwd=cwd, check=True)


def wasm_evidence(path, inspector):
    if not path:
        return None, None
    wasm = path.read_bytes()
    wasm_hash = hashlib.sha256(wasm).hexdigest()
    if not inspector:
        return wasm_hash, None

    with tempfile.TemporaryDirectory(prefix="soroban-lean-inspect-") as directory:
        artifact = Path(directory) / "contract.wasm"
        artifact.write_bytes(wasm)
        result = subprocess.run(
            [str(inspector.resolve()), "--inspect", str(artifact)],
            check=False, capture_output=True, text=True,
        )
    if result.returncode != 0:
        raise ValueError(f"Wasm inspection failed: {result.stdout.strip() or result.stderr.strip()}")
    report = json.loads(result.stdout)
    if not isinstance(report, dict) or report.get("status") != "ok":
        raise ValueError(f"invalid Wasm inspection report: {report!r}")

    inventory = json.loads((ROOT / "coverage" / "protocol-30.json").read_text())
    proofs = json.loads((ROOT / "coverage" / "proofs.json").read_text())
    known = {
        tuple(target["import"]): target
        for target in inventory["targets"]
        if "import" in target
    }
    for entry in report["imports"]:
        target = known.get((entry["module"], entry["field"]))
        entry["target"] = target["id"] if target else None
        entry["proof_scope"] = proofs.get(entry["target"], {}).get("scope")
        entry["protocol_eligible"] = bool(target and all(
            (target["min_protocol"] is None or target["min_protocol"] <= version)
            and (target["max_protocol"] is None or version <= target["max_protocol"])
            for version in (report["ledger_protocol"], report["interface_protocol"])
        ))
    report["host_revision"] = inventory["host_revision"]
    return wasm_hash, report


def build_package(args, output):
    aeneas_source = (
        f"path = {json.dumps(str(args.aeneas_library.resolve()))}"
        if args.aeneas_library else
        'git = "https://github.com/AeneasVerif/aeneas"\n'
        f'rev = "{AENEAS_TAG}"\nsubDir = "backends/lean"'
    )
    (output / "lakefile.toml").write_text(
        f'name = "extracted_contract"\n'
        f'defaultTargets = ["{args.name}"]\n\n'
        f'[[lean_lib]]\nname = "{args.name}"\n\n'
        '[[require]]\nname = "soroban_lean"\n'
        f'path = {json.dumps(str(ROOT))}\n\n'
        f'[[require]]\nname = "aeneas"\n{aeneas_source}\n'
    )
    shutil.copyfile(ROOT / "lean-toolchain", output / "lean-toolchain")


def install_external_models(code, models):
    missing = []
    for template in sorted(code.glob(f"*{EXTERNAL_SUFFIX}")):
        name = template.name.removesuffix(EXTERNAL_SUFFIX) + ".lean"
        supplied = models / name if models else None
        if supplied and supplied.is_file():
            shutil.copyfile(supplied, code / name)
        elif not (code / name).is_file():
            missing.append(str((code / name).relative_to(code.parent.parent)))
    return missing


def extract(args):
    manifest = args.manifest.resolve()
    if not manifest.is_file() or manifest.name != "Cargo.toml":
        raise ValueError("--manifest must point to a Cargo.toml")
    crate = manifest.parent
    output = args.output.resolve()
    if output == crate or output in crate.parents:
        raise ValueError("the output must be separate from the Rust crate")
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty output directory: {output}")
    charon = executable(args.charon, "charon")
    aeneas = executable(args.aeneas, "aeneas")
    wasm_hash, inspection = wasm_evidence(args.wasm, args.wasm_inspector)
    output.mkdir(parents=True, exist_ok=True)
    code = output / args.name / "Code"
    code.mkdir(parents=True)
    llbc = output / "contract.llbc"
    roots = [token for name in args.root for token in ("--start-from", name)]
    opaque = [token for name in args.opaque for token in ("--opaque", name)]
    cargo = ["--", *args.cargo_arg] if args.cargo_arg else []
    run([charon, "cargo", "--preset=aeneas", "--dest-file", llbc, *roots, *opaque, *cargo], crate)
    run([
        aeneas, "-backend", "lean", "-dest", output,
        "-subdir", f"{args.name}/Code", "-namespace", f"{args.name}.Code",
        "-split-files", "-abort-on-error", llbc,
    ], crate)
    if not (code / "Funs.lean").is_file():
        raise ValueError("Aeneas did not generate the expected Code/Funs.lean")
    missing = install_external_models(code, args.external_models)
    build_package(args, output)
    bridge = output / args.name / "Bridge.lean"
    if args.bridge:
        shutil.copyfile(args.bridge, bridge)
    imports = ["import SorobanLean", f"import {args.name}.Code.Funs"]
    if args.bridge:
        imports.append(f"import {args.name}.Bridge")
    audits = [f"#audit_soroban_theorem {name}" for name in args.theorem]
    (output / f"{args.name}.lean").write_text("\n".join([*imports, "", *audits, ""]))

    report = {
        "manifest": str(manifest),
        "manifest_sha256": digest(manifest),
        "rust_roots": args.root,
        "opaque_items": args.opaque,
        "cargo_arguments": args.cargo_arg,
        "cargo_lock_sha256": digest(crate / "Cargo.lock") if (crate / "Cargo.lock").is_file() else None,
        "llbc_sha256": digest(llbc),
        "aeneas_sha256": digest(Path(aeneas)),
        "charon_sha256": digest(Path(charon)),
        "wasm_sha256": wasm_hash,
        "wasm_inspection": inspection,
        "bridge_sha256": digest(bridge) if args.bridge else None,
        "scope": "rust-source-model",
        "lean_build_checked": False,
        "missing_external_models": missing,
        "requested_theorems": args.theorem,
        "checked_theorems": [],
    }
    report_path = output / "extraction.json"
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    if args.check:
        if missing:
            raise ValueError(f"provide Lean models for: {', '.join(missing)}")
        run(["lake", "build"], output)
        report["lean_build_checked"] = True
        report["checked_theorems"] = args.theorem
        report_path.write_text(json.dumps(report, indent=2) + "\n")
    print(report_path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--name", required=True)
    parser.add_argument("--root", action="append", default=[], help="Charon item filter")
    parser.add_argument("--opaque", action="append", default=[], help="delegate a Rust item to a Lean model")
    parser.add_argument("--cargo-arg", action="append", default=[], help="argument to pass to Cargo")
    parser.add_argument("--charon", type=Path)
    parser.add_argument("--aeneas", type=Path)
    parser.add_argument("--aeneas-library", type=Path, help="local backends/lean checkout")
    parser.add_argument("--external-models", type=Path)
    parser.add_argument("--bridge", type=Path, help="Lean file importing generated and host modules")
    parser.add_argument("--theorem", action="append", default=[], help="fully qualified theorem")
    parser.add_argument("--wasm", type=Path, help="record an independently built Wasm hash")
    parser.add_argument("--wasm-inspector", type=Path, help="use the built soroban-vm to inspect Wasm")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not MODULE_NAME.fullmatch(args.name):
        parser.error("--name must be a single capitalized Lean module name")
    if not all(DECLARATION.fullmatch(name) for name in args.theorem):
        parser.error("--theorem requires fully qualified Lean identifiers")
    if args.theorem and not (args.check and args.bridge):
        parser.error("--theorem requires --check and a --bridge file")
    if args.wasm_inspector and not args.wasm:
        parser.error("--wasm-inspector requires --wasm")
    try:
        extract(args)
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
