"""Inspect exact guest Wasm bytes and map declared imports to protocol evidence."""

from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

from coverage import check_theorems, inventory_targets, validate_entries


ROOT = Path(__file__).resolve().parents[1]


def inspect_wasm(wasm: bytes, inspector: Path) -> dict:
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
    return report


def annotate_imports(report: dict, inventory: dict, proofs: dict) -> None:
    known = {tuple(target["import"]): target for target in inventory["targets"] if "import" in target}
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


def write_host_obligations(output: Path, artifacts: list[dict]) -> dict:
    subprocess.run(["lake", "build", "soroban-vm"], cwd=ROOT, check=True)
    inspector = ROOT / ".lake/build/bin/soroban-vm"
    inventory_bytes = (ROOT / "coverage/protocol-30.json").read_bytes()
    proof_bytes = (ROOT / "coverage/proofs.json").read_bytes()
    inventory = json.loads(inventory_bytes)
    proofs = validate_entries(inventory_targets(inventory), json.loads(proof_bytes))

    inspected = []
    targets, unmapped = set(), set()
    for artifact in artifacts:
        wasm = (output / artifact["wasm_file"]).read_bytes()
        if sha256(wasm).hexdigest() != artifact["sha256"]:
            raise ValueError(f"Wasm changed before host import inspection: {artifact['module']}")
        inspection = inspect_wasm(wasm, inspector)
        if inspection["ledger_protocol"] != inventory["protocol"]:
            raise ValueError("Wasm inspector and host inventory use different ledger protocols")
        annotate_imports(inspection, inventory, proofs)
        for entry in inspection["imports"]:
            if entry["target"] is not None:
                targets.add(entry["target"])
            else:
                unmapped.add((entry["module"], entry["field"]))
        inspected.append({
            "module": artifact["module"],
            "wasm_file": artifact["wasm_file"],
            "sha256": artifact["sha256"],
            "interface_protocol": inspection["interface_protocol"],
            "interface_prerelease": inspection["interface_prerelease"],
            "function_exports": inspection["function_exports"],
            "imports": inspection["imports"],
        })

    execution = {target: proofs[target] for target in targets
                 if proofs.get(target, {}).get("scope") == "execution"}
    if execution:
        check_theorems(execution, inventory, audit_models=False)

    report = {
        "scope": "declared-wasm-host-imports",
        "ledger_protocol": inventory["protocol"],
        "host_revision": inventory["host_revision"],
        "inventory_sha256": sha256(inventory_bytes).hexdigest(),
        "proof_registry_sha256": sha256(proof_bytes).hexdigest(),
        "artifacts": inspected,
        "host_targets": [
            {
                **{key: target[key] for key in ("id", "import", "parameters", "result", "min_protocol", "max_protocol")},
                "registered_scope": proofs.get(target["id"], {}).get("scope"),
                "registered_theorems": proofs.get(target["id"], {}).get("theorems", []),
                **({"checked_correspondence": execution[target["id"]]["correspondence"]}
                   if target["id"] in execution else {}),
            }
            for target in inventory["targets"] if target["id"] in targets
        ],
        "unmapped_imports": [{"module": module, "field": field} for module, field in sorted(unmapped)],
    }
    path = output / "host-obligations.json"
    encoded = (json.dumps(report, indent=2) + "\n").encode()
    path.write_bytes(encoded)
    return {"file": path.name, "sha256": sha256(encoded).hexdigest()}
