"""Installed CLI checks for the two planning templates and reviewed signatures."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]


def check(example, root):
    project = ROOT / "examples" / example
    root.mkdir()

    def cli(*args, expected=0):
        proc = subprocess.run([os.environ.get("SRBL_BIN", "srbl"), *args, "--json"],
                              cwd=project, text=True, stdout=subprocess.PIPE, timeout=600)
        if proc.returncode != expected:
            raise RuntimeError(f"Unexpected exit {proc.returncode} for {args}: {proc.stdout}")
        return json.loads(proc.stdout)

    fee = example == "fee-split"
    original = "exact-fee.json" if fee else "srbl.json"
    manifest = json.loads((project / original).read_text())
    scanned = cli("scan", "--workspace", "contract", "--out", root / "scan")
    extracted = cli("extract", "--manifest", original, "--out", root / "audit")
    plan = cli("plan", "--scan", scanned["report"], "--rust-inventory", extracted["rust_inventory"],
               "--requirements", "additional/requirements.json", "--module", manifest["module"],
               "--out", root / "plan")
    if plan["unassigned"] != ([] if fee else ["announce_limit"]):
        raise RuntimeError(f"Unexpected requirement mapping: {plan}")
    draft, = json.loads(Path(plan["report"]).read_text())["requirements"]
    signatures = root / "plan/Signatures.lean.in"
    # The storage read-back helper is an intermediate theorem outside the locked public list.
    manifest.pop("statement_lock")
    manifest["properties"] = [draft["property"]]
    with tempfile.NamedTemporaryFile(dir=project, suffix=".json") as fixture:
        Path(fixture.name).write_text(json.dumps(manifest))
        cli("statements", "--manifest", fixture.name, "--signatures", signatures, "--out", root / "checked")
        wrong = root / "mismatch.lean"
        wrong.write_text(signatures.read_text().split(": Prop :=")[0] + ": Prop := True\n")
        error = cli("statements", "--manifest", fixture.name, "--signatures", wrong,
                    "--out", root / "mismatch", expected=2)
        if "reviewed theorem type changed" not in error["error"] or (root / "mismatch/theorems.lock.json").exists():
            raise RuntimeError(f"Signature drift was not rejected: {error}")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        for name in ("fee-split", "storage-contract"):
            check(name, Path(work) / name)
            print(f"{name} planning and signature checks passed")
