"""Run the v1 storage proof, independent statements, extra effects and omission tests."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

PROJECT = Path(__file__).resolve().parents[2] / "examples/storage-contract"
EXTRA = PROJECT / "additional"
MANIFEST = PROJECT / "srbl.json"
INV = "limit-slot-type"
PRESERVE = {"get_limit": "get_limit_preserves_type", "set_limit": "set_limit_preserves_type",
            "announce_limit": "announcement_preserves_limit_type"}
PREFIX = "StorageContractProof."


def read(path):
    return json.loads(path.read_text())


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def cli(out, label, cmd, manifest, *flags, code=0):
    args = [os.environ["SRBL_BIN"], cmd, "--manifest", manifest, "--out", out / label, "--json", *flags]
    run = subprocess.run(args, cwd=out, text=True, capture_output=True)
    (out / f"{label}.json").write_text(run.stdout)
    (out / f"{label}.log").write_text(run.stderr)
    require(run.returncode == code, f"{label} exited {run.returncode}: {run.stdout} {run.stderr}")
    return json.loads(run.stdout)


def omissions(out):
    # First omit only a preservation proof. Then shrink both the invariant
    # and its lock so that only the actual Wasm inventory reveals the gap.
    root = out / "partial"
    root.mkdir()
    manifest = root / "srbl.json"
    spec = read(MANIFEST)
    invariant = next(p for p in spec["properties"] if p["id"] == INV)
    excluded = invariant["preservation"].pop("announce_limit")
    manifest.write_text(json.dumps(spec))
    invalid = cli(out, "invalid", "verify", manifest, "--require-coverage", code=2)
    require("preservation theorem for each" in invalid["error"], "omission did not fail parsing")
    invariant["endpoints"].remove("announce_limit")
    manifest.write_text(json.dumps(spec))
    lock = read(PROJECT / spec["statement_lock"])
    del lock["sha256"][excluded]
    (root / spec["statement_lock"]).write_text(json.dumps(lock))
    shutil.copytree(PROJECT / "contract", root / "contract", ignore=shutil.ignore_patterns("target"))
    (root / "lean").mkdir()
    shutil.copy(PROJECT / "lean/lean-toolchain", root / "lean")
    cli(out, "omitted", "verify", manifest, "--require-coverage", code=1)
    report = read(out / "omitted/report.json")
    require(report["status"] == "failed" and report["stages"][-1]["name"] == "inventory" and
            report["invariants"][INV]["unclassified_endpoints"] == ["announce_limit"] and
            not report["unmapped_endpoints"], "missing transition was not detected at inventory")
    return report["error"]


def effects(out):
    # Build the existing proof as an import without writing an olean into the example.
    module = out / "StorageContractProof.olean"
    with (out / "effects.log").open("w") as log:
        subprocess.run(["lake", "env", "lean", "-o", module, "StorageContractProof.lean"],
                       cwd=PROJECT / "lean", stdout=log, stderr=log, check=True)
        subprocess.run(["lake", "env", "lean", "--root", EXTRA, EXTRA / "Effects.lean"],
                       cwd=PROJECT / "lean", stdout=log, stderr=log, check=True,
                       env={**os.environ, "LEAN_PATH": str(out)})


def exercise(out):
    out.mkdir(parents=True)
    os.environ.update(CARGO_NET_OFFLINE="true", MATHLIB_NO_CACHE_ON_UPDATE="1")
    for key in ("CARGO_TARGET_DIR", "PYTHONPATH", "LEAN_PATH"):
        os.environ.pop(key, None)
    cli(out, "verified", "verify", MANIFEST, "--require-coverage")
    report = read(out / "verified/report.json")
    require(report["status"] == "passed" and report["endpoints"] == sorted(PRESERVE)
            and not report["invariants"][INV]["unclassified_endpoints"], "unexpected endpoint coverage")
    for ep in PRESERVE:
        candidate, = report["endpoint_source_candidates"][ep]
        require(candidate["lean"] == ["storage_contract_aeneas.LimitContract." + ep], "wrong public root")
    props = {p["id"]: p for p in report["properties"]}
    require(len(props) == 9 and all(p["status"] == "lean_checked" for p in props.values()), "unchecked rule")
    require(props[INV]["initialization"] == PREFIX + "empty_limit_is_typed" and
            props[INV]["preservation"] == {ep: PREFIX + thm for ep, thm in PRESERVE.items()} and
            props["limit-type-after-calls"]["theorem"] == PREFIX + "limit_type_after_calls",
            "base, transition or finite-call mapping changed")
    result = cli(out, "signatures", "statements", MANIFEST, "--signatures", EXTRA / "Signatures.lean")
    require(result["status"] == "review_required" and len(report["theorem_type_sha256"]) == 12 and
            Path(result["lock"]).read_bytes() == (PROJECT / "theorems.lock.json").read_bytes(),
            "independently elaborated statements differ")
    effects(out)
    summary = {"format": "srbl-storage-regression-v1", "endpoints": report["endpoints"],
               "properties": len(props), "signatures": len(report["theorem_type_sha256"]),
               "scope": "extracted calls with modeled transactions", "wasm_sha256": report["wasm_sha256"],
               "review": read(out / "verified/evidence.json")["status"], "omission": omissions(out)}
    (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    exercise(parser.parse_args().out.resolve())
