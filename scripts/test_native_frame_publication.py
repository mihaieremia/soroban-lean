#!/usr/bin/env python3
"""Audit the joined pinned frame rollback and InvokeContract publication."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

from test_native_invoke_publication import EXAMPLE, ROOT, digest
from test_native_dispatch_x2_shared_host import verify_hash
from wasm_lean import write_artifact_module


def check_invoke_entry(path, frame_path, inventory):
    report_path = path / "native-invoke-frame-entry.json"
    entry = json.loads(report_path.read_bytes())
    if (entry["host_revision"], entry["protocol"]) != (inventory["host_revision"], inventory["protocol"]):
        raise ValueError("invoke entry proof uses a different protocol pin")
    verify_hash(frame_path, entry["frame_report_sha256"])
    if "NativeInvokeFrameEntry.wasm_error_routes_to_outer_rollback" not in entry["checked_theorems"]:
        raise ValueError("invoke entry report is missing the Wasm error routing theorem")
    example = ROOT / "examples/native-invoke-frame-entry"
    bridge = example / "InvokeEntry.lean"
    verify_hash(bridge, entry["proof_source_sha256"])
    return report_path, {
        "NativeInvokeFrameEntry.lean": bridge,
        "NativeInvokeFrameEntry/Publication.lean": example / "Publication.lean",
    }


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty evidence directory: {output}")
    frame_path = args.frame / "native-frame-rollback.json"
    publication_path = args.publication / "native-invoke-publication.json"
    frame = json.loads(frame_path.read_bytes())
    publication = json.loads(publication_path.read_bytes())
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_bytes())
    for report in (frame, publication):
        if (report["host_revision"], report["protocol"]) != (inventory["host_revision"], inventory["protocol"]):
            raise ValueError("component proof uses a different protocol pin")
    if not {"NativeFrameRollback.restored_snapshot", "NativeFrameRollback.returned_error_routed"} <= set(
        frame["checked_theorems"]
    ):
        raise ValueError("frame report is missing restoration and error routing")

    native = publication["native_probe"]
    observations = args.publication / "native-observations.txt"
    verify_hash(observations, native["observations_sha256"])
    if observations.read_text().splitlines() != native["observations"]:
        raise ValueError("native publication observations differ from the report")
    verify_hash(args.publication / "contract.wasm", native["artifact_sha256"])
    verify_hash(EXAMPLE / "contract.wat", native["wat_sha256"])
    verify_hash(EXAMPLE / "probe.rs", native["probe_sha256"])

    frame_source = ROOT / "examples/native-frame-rollback/FrameRollback.lean"
    verify_hash(frame_source, frame["proof_source_sha256"])
    sources = {"NativeFrameRollback.lean": frame_source}
    for name in ("Code/Types", "Code/Funs", "Bridge"):
        relative = f"NativeInvokePublication/{name}.lean"
        source = EXAMPLE / "Bridge.lean" if name == "Bridge" else args.publication / "proof" / relative
        verify_hash(source, publication["lean_audit"]["lean_sources_sha256"][relative])
        sources[relative] = source
    joined = "NativeInvokePublication/FramePublication.lean"
    sources[joined] = EXAMPLE / "FramePublication.lean"
    audits = [line.split()[1] for line in sources[joined].read_text().splitlines()
              if line.startswith("#audit_soroban_theorem ")]
    if "NativeInvokePublication.FramePublication.restored_frame_rejects_without_publication" not in audits:
        raise ValueError("missing joined rollback and publication theorem")
    components = [frame_path, publication_path]
    if args.invoke_entry is not None:
        report, entry_sources = check_invoke_entry(args.invoke_entry, frame_path, inventory)
        sources.update(entry_sources)
        components.append(report)
        entry_theorems = [
            f"NativeInvokeFrameEntry.Publication.{theorem}" for theorem in
            ("direct_wasm_error_routes_to_publication", "direct_wasm_success_is_published")
        ]
        audited = sources["NativeInvokeFrameEntry/Publication.lean"].read_text().splitlines()
        if not all(f"#audit_soroban_theorem {theorem}" in audited for theorem in entry_theorems):
            raise ValueError("missing joined invoke entry publication theorem")
        audits.extend(entry_theorems)

    proof = output / "proof"
    wasm = args.publication / "contract.wasm"
    artifact = write_artifact_module(wasm.read_bytes(), proof, "NativeInvokePublication", "FixtureBytes")
    sources[artifact["file"]] = proof / artifact["file"]
    fixture = "NativeInvokePublication/FixtureModel.lean"
    sources[fixture] = EXAMPLE / "FixtureModel.lean"
    fixture_theorem = "NativeInvokePublication.FixtureModel.exact_fixture_outcomes"
    if f"#audit_soroban_artifact_theorem {fixture_theorem} for {artifact['definition']}" not in (
        sources[fixture].read_text().splitlines()
    ):
        raise ValueError("missing exact Wasm model audit for the publication fixture")

    env = {**os.environ, "LEAN_PATH": str(proof)}
    for relative, source in sources.items():
        target = proof / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        if source != target:
            shutil.copyfile(source, target)
        subprocess.run(["lake", "env", "lean", f"--root={proof}", "-o", target.with_suffix(".olean"), target],
                       cwd=args.lean_env, env=env, check=True)
    report = output / "native-frame-publication.json"
    report.write_text(json.dumps({
        "scope": "pinned-returned-frame-error-through-InvokeContract-publication",
        "protocol": inventory["protocol"],
        "host_revision": inventory["host_revision"],
        "components_sha256": {path.name: digest(path) for path in components},
        "proof_sources_sha256": {relative: digest(proof / relative) for relative in sources},
        "checked_theorems": audits,
        "fixture_model": {**artifact, "theorem": fixture_theorem},
        "native_probe": {"artifact_sha256": native["artifact_sha256"], "observations": native["observations"]},
        "boundaries": [
            "The frame proof starts with the necessary borrows and lifecycle hooks admitted.",
            ("Direct Wasm entry joins publication under projected decoding, instance resolution, VM construction, and inner frame effects."
             if args.invoke_entry is not None else "Failure entering publication is supplied by the outer frame result."),
            "Authorization tracker cleanup, memory refund, and Host finalization use projected results.",
            "The projection compares the error word and publication shape. Per-entry XDR and persistent ledger application are outside scope.",
            "The exact fixture theorem evaluates the guest model under the probe's starting storage projection and does not derive native Wasmi correspondence for these imports.",
        ],
    }, indent=2) + "\n")
    print(report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("frame", "publication", "lean-env", "output"):
        parser.add_argument(f"--{option}", type=lambda value: Path(value).resolve(), required=True)
    parser.add_argument("--invoke-entry", type=Path, help="optional checked direct Wasm invocation entry")
    try:
        check(parser.parse_args())
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native frame publication audit failed: {error}\n")
