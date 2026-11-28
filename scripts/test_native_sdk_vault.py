#!/usr/bin/env python3
"""Replay the exact SDK vault and token in the pinned enforcing host."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

from test_native_dispatch_x2_shared_host import verify_hash
from test_native_invoke_publication import ENTRY, ROOT, RUST_TOOLCHAIN, SOURCES, archive, digest, packages, verify_lock


EXAMPLE = ROOT / "examples/sdk-token-vault"
BUDGET = "soroban-env-host/src/budget.rs"
BUDGET_SHA256 = "2ce3d7ba5c0c1ad1593a4e76c2ab1b7d88d5aede0501e875dd99902f8346fe80"
ARTIFACTS = ("SdkTokenVault/Artifact.wasm", "SdkTokenVault/Token.wasm")
THEOREMS = {f"SdkTokenVault.{name}" for name in (
    "deposit_and_rollback", "deposit_amounts", "deposit_rollbacks", "receipt_overflow_rolls_back",
)}
OBSERVATIONS = [
    "amounts=0..100 committed=101 missing_transfer_auth=101 late_abort=101",
    "deposit25 donor_balance=75 vault_balance=35 receipt=32",
    "receipt_overflow error=WasmVm/InvalidAction ledger_changes=0 events=0",
    "budget_exhaustion error=Budget/ExceededLimit ledger_changes=0 events=0",
]


def sdk_inputs(path):
    reproduction_file = path / "source-reproduction.json"
    reproduction = json.loads(reproduction_file.read_bytes())
    if reproduction["scope"] != "reproduced-locked-sdk-build":
        raise ValueError("expected a reproduced locked SDK build")
    binding = reproduction["lean_proof_report"]
    if binding["file"] not in {"wasm-proof.json", "extraction.json"}:
        raise ValueError("unknown SDK proof report")
    proof_file = path / binding["file"]
    verify_hash(proof_file, binding["sha256"])
    proof = json.loads(proof_file.read_bytes())
    if binding["file"] == "extraction.json":
        proof = proof["wasm_proof"]
    verify_hash(EXAMPLE / "WasmProof.lean", proof["proof_sha256"])
    if not THEOREMS <= set(proof["checked_theorems"]):
        raise ValueError("SDK proof is missing a vault accounting or rollback theorem")
    proved = [proof["artifact"], *proof["linked_artifacts"]]
    if proved != reproduction["artifacts"] or tuple(item["wasm_file"] for item in proved) != ARTIFACTS:
        raise ValueError("expected the same ordered vault and token artifacts in both reports")
    artifacts = {}
    for item in proved:
        relative = item["wasm_file"]
        verify_hash(path / relative, item["sha256"])
        verify_hash(path / item["file"], item["lean_sha256"])
        artifacts[relative] = item["sha256"]
    return artifacts, {file.name: digest(file) for file in (reproduction_file, proof_file)}


def native_run(args, source, lock, revision, output, paths):
    probes = {ENTRY: "native_probe.rs", BUDGET: "native_budget_probe.rs"}
    verify_hash(source / BUDGET, BUDGET_SHA256)
    for file, probe in probes.items():
        with (source / file).open("ab") as entry:
            entry.write(b"\n\n" + (EXAMPLE / probe).read_bytes())
    runtime = output / "runtime"
    (runtime / "src").mkdir(parents=True)
    name = "native_sdk_vault_probe"
    (runtime / "Cargo.toml").write_text(
        f'[package]\nname = "{name}"\nversion = "0.0.0"\nedition = "2021"\n'
        '[dependencies]\nsoroban-env-host = { path = "../source/soroban-env-host" }\n',
    )
    (runtime / "src/main.rs").write_text(
        'fn main() -> Result<(), Box<dyn std::error::Error>> {\n'
        '    let mut paths = std::env::args_os().skip(1);\n'
        '    let vault = std::fs::read(paths.next().expect("vault fixture"))?;\n'
        '    let token = std::fs::read(paths.next().expect("token fixture"))?;\n'
        '    soroban_env_host::e2e_invoke::native_sdk_vault_probe(&vault, &token)?;\n'
        '    Ok(())\n}\n',
    )
    (runtime / "Cargo.lock").write_bytes(lock)
    env = {**os.environ, "RUSTUP_TOOLCHAIN": RUST_TOOLCHAIN, "GIT_REVISION": revision}
    with (output / "runtime.log").open("w") as log:
        subprocess.run(["cargo", "build"], cwd=runtime, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
        resolved = {item for item in packages((runtime / "Cargo.lock").read_text()) if item[0] != name}
        if not resolved <= packages(lock.decode()):
            raise ValueError("vault probe resolved dependencies outside the pinned lock")
        result = subprocess.run(
            ["cargo", "run", "--locked", "--", *paths], cwd=runtime, env=env,
            stdout=subprocess.PIPE, stderr=log, text=True, check=True,
        )
    observations = output / "native-observations.txt"
    observations.write_text(result.stdout)
    if result.stdout.splitlines() != OBSERVATIONS:
        raise ValueError("unexpected native SDK vault observations")
    return {
        "observations": OBSERVATIONS,
        "observations_sha256": digest(observations),
        "probe_sources_sha256": {probe: digest(EXAMPLE / probe) for probe in probes.values()},
        "runtime_lock_sha256": digest(runtime / "Cargo.lock"),
    }


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty evidence directory: {output}")
    sdk = args.sdk.resolve()
    artifacts, reports = sdk_inputs(sdk)
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_bytes())
    revision = inventory["host_revision"]
    lock = verify_lock(args.host, inventory)
    source = output / "source"
    archive(args, revision, source)
    paths = []
    for relative, sha256 in artifacts.items():
        destination = output / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(sdk / relative, destination)
        verify_hash(destination, sha256)
        paths.append(destination)
    native = native_run(args, source, lock, revision, output, paths)
    report = output / "native-sdk-vault.json"
    report.write_text(json.dumps({
        "scope": "exact-linked-SDK-vault-and-token-native-enforcing-InvokeContract",
        "protocol": inventory["protocol"],
        "host_revision": revision,
        "host_sources_sha256": {**SOURCES, BUDGET: BUDGET_SHA256},
        "host_lock_sha256": digest(source / "Cargo.lock"),
        "rust_toolchain": RUST_TOOLCHAIN,
        "sdk_reports_sha256": reports,
        "artifacts_sha256": artifacts,
        "native_probe": native,
        "initial_state": {"donor_tokens": 100, "vault_tokens": 10, "donor_receipt": 7, "ledger_sequence": 0},
        "boundaries": [
            "Uses the fixed ledger and source-account authorization of the checked SDK fixture.",
            "Runs the archived enforcing host entry directly through its XDR API and compares published ledger changes.",
            "Reports native observations tied to the same Wasm as the Lean model. A universal execution refinement and Stellar Core ledger application remain open.",
        ],
    }, indent=2) + "\n")
    print(report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("host", "sdk", "output"):
        parser.add_argument(f"--{name}", type=lambda value: Path(value).resolve(), required=True)
    try:
        check(parser.parse_args())
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native SDK vault audit failed: {error}\n")
