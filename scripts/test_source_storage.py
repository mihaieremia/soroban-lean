#!/usr/bin/env python3
"""Extract and audit the unchanged storage-ledger source and its stateful model."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / "examples" / "storage-ledger"
METHODS = ("put", "put_then_panic")
RUST_ROOTS = [f"crate::StorageLedger::{method}" for method in METHODS]
OPAQUE_WRITE = "crate::write"
SOURCE_THEOREMS = [f"StoragePut.Code.StorageLedger.{method}M_source" for method in METHODS]
BRIDGE_THEOREMS = [
    "StoragePut.Bridge.put_storage_matches_host",
    "StoragePut.Bridge.put_source_erasure",
    "StoragePut.Bridge.put_failure_rolls_back",
    "StoragePut.Bridge.put_then_panic_rolls_back",
]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_fields(actual, expected, context):
    for key, value in expected.items():
        if key not in actual or actual[key] != value:
            raise ValueError(f"{context}.{key}: expected {value!r}, got {actual.get(key)!r}")


def run_extraction(args):
    command = [
        sys.executable, str(ROOT / "scripts" / "extract.py"),
        "--manifest", str(FIXTURE / "Cargo.toml"),
        "--output", str(args.output.resolve()),
        "--name", "StoragePut",
        "--opaque", OPAQUE_WRITE,
        "--effect-external", "write",
        "--external-models", str(FIXTURE / "SourceModels"),
        "--bridge", str(FIXTURE / "SourceBridge.lean"),
        "--cargo-arg=--locked",
        "--check",
    ]
    for rust_root, method in zip(RUST_ROOTS, METHODS):
        command.extend(("--root", rust_root, "--effect-root", f"StorageLedger.{method}"))
    for option in ("charon", "aeneas", "aeneas_library", "wasm", "wasm_inspector"):
        value = getattr(args, option)
        if value:
            command.extend(("--" + option.replace("_", "-"), str(value.resolve())))
    for theorem in BRIDGE_THEOREMS:
        command.extend(("--theorem", theorem))
    subprocess.run(command, cwd=ROOT, check=True)


def check_manifest(args, source_digest):
    output = args.output.resolve()
    data = json.loads((output / "extraction.json").read_text())
    models = {
        f"StoragePut/Code/{name}": digest(FIXTURE / "SourceModels" / name)
        for name in ("TypesExternal.lean", "FunsExternal.lean")
    }
    for path, checksum in models.items():
        if digest(output / path) != checksum:
            raise ValueError(f"installed model differs from its fixture source: {path}")
    bridge_digest = digest(FIXTURE / "SourceBridge.lean")
    if digest(output / "StoragePut" / "Bridge.lean") != bridge_digest:
        raise ValueError("installed Lean bridge differs from its fixture source")
    check_fields(data, {
        "scope": "rust-source-model",
        "manifest_sha256": digest(FIXTURE / "Cargo.toml"),
        "cargo_lock_sha256": digest(FIXTURE / "Cargo.lock"),
        "cargo_arguments": ["--locked"],
        "rust_roots": RUST_ROOTS,
        "opaque_items": [OPAQUE_WRITE],
        "translated_local_sources_sha256": {"src/lib.rs": source_digest},
        "llbc_sha256": digest(output / "contract.llbc"),
        "translation_sha256": digest(output / "translation.json"),
        "generated_functions_sha256": digest(output / "StoragePut" / "Code" / "Funs.lean"),
        "bridge_sha256": bridge_digest,
        "lean_build_checked": True,
        "missing_external_models": [],
        "external_models_sha256": models,
        "requested_theorems": BRIDGE_THEOREMS,
        "checked_theorems": [*SOURCE_THEOREMS, *BRIDGE_THEOREMS],
        "wasm_sha256": digest(args.wasm) if args.wasm else None,
    }, "extraction")
    for tool in ("charon", "aeneas"):
        executable = getattr(args, tool)
        if executable:
            check_fields(data, {f"{tool}_sha256": digest(executable)}, "extraction")
    effects = data["effect_lift"]
    effect_file = "StoragePut/Code/Effects.lean"
    check_fields(effects, {
        "file": effect_file,
        "module": "StoragePut.Code.Effects",
        "sha256": digest(output / effect_file),
    }, "extraction.effect_lift")
    functions = effects["functions"]
    if len(functions) != len(METHODS):
        raise ValueError(f"expected {len(METHODS)} lifted functions, got {functions!r}")
    for method, function, theorem in zip(METHODS, functions, SOURCE_THEOREMS):
        source = f"StoragePut.Code.StorageLedger.{method}"
        check_fields(function, {
            "source": source,
            "lifted": f"{source}M",
            "source_theorem": theorem,
            "externals": ["write"],
            "lifts_failure": method == "put_then_panic",
        }, f"lifted {method}")
    if args.wasm_inspector:
        inspection = data["wasm_inspection"]
        check_fields(inspection, {"status": "ok"}, "Wasm inspection")
        missing = set(METHODS) - {entry["name"] for entry in inspection["function_exports"]}
        if missing:
            raise ValueError(f"inspected Wasm is missing storage exports: {', '.join(sorted(missing))}")
    if digest(FIXTURE / "src" / "lib.rs") != source_digest:
        raise ValueError("storage-ledger Rust source changed during extraction")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True, help="empty extraction directory")
    parser.add_argument("--charon", type=Path)
    parser.add_argument("--aeneas", type=Path)
    parser.add_argument("--aeneas-library", type=Path)
    parser.add_argument("--wasm", type=Path, help="independently compiled storage-ledger Wasm")
    parser.add_argument("--wasm-inspector", type=Path, help="built soroban-vm binary")
    args = parser.parse_args()
    if args.wasm_inspector and not args.wasm:
        parser.error("--wasm-inspector requires --wasm")
    try:
        source_digest = digest(FIXTURE / "src" / "lib.rs")
        run_extraction(args)
        check_manifest(args, source_digest)
    except (OSError, KeyError, TypeError, ValueError, subprocess.SubprocessError) as error:
        parser.exit(1, f"storage source extraction failed: {error}\n")
    print(f"Audited {len(SOURCE_THEOREMS)} lift theorems and {len(BRIDGE_THEOREMS)} source-model bridge theorems")


if __name__ == "__main__":
    main()
