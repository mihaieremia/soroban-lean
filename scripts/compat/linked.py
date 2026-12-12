"""Recheck the linked decision suite with SDK model proofs and direct instance observations."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

FIXTURE = Path(__file__).resolve().parents[2] / "examples/two-contract/linked"
CLAIMS = ("empty", "write_spec", "late_rejection", "overflow", "correspondence")


def prepare_manifest(out):
    spec = json.loads((FIXTURE / "suite.json").read_text())
    spec["regressions"]["instances"] = {
        "package": "mirror", "target": "observed", "case": "instance_slots_match_transaction"}
    spec["properties"]["host_projection"] = {
        "statement": "For distinct contracts with well-typed or absent TOTAL slots and a permitted nested "
                     "call, the decoded SDK model agrees with the extracted transaction on return and both "
                     "totals, frames other entries and rolls back on abort or late rejection.",
        "endpoints": ["mirror.sync", "meter.add"],
        "proofs": [{"module": "LinkedHost", "theorem": "LinkedHost." + name} for name in CLAIMS],
        "regressions": ["instances"],
    }
    spec["assumptions"] += [
        "Decoded add dispatch and wrapper control flow are modeled manually. Overflow denotes a generic abort.",
        "Instance slots are restored and available within budget. VM behavior and instance flush are outside the model.",
        "The direct storage observations sample fresh test-host Wasm calls and do not establish wrapper equivalence.",
    ]
    shutil.copyfile(FIXTURE / "extract.sh", out / "extract.sh")
    path = out / "suite.json"
    path.write_text(json.dumps(spec, indent=2) + "\n")
    return path


def negative_controls(out, lean):
    source = (lean / "LinkedHost.lean").read_text()
    for name, old, new in [
        ("WrongContext", "(meter delta)", "(fun _ => meter delta ctx)"),
        ("WrongCap", "if n.val > cap.val then", "if n.val > cap.val + 1 then"),
    ]:
        if source.count(old) != 1:
            raise ValueError(f"control no longer matches: {name}")
        candidate = out / f"{name}.lean"
        candidate.write_text(source.replace(old, new))
        result = subprocess.run(["lake", "env", "lean", "--root", out, candidate], cwd=lean,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=90)
        (out / f"{name}.log").write_text(result.stdout)
        if not result.returncode or "error: unsolved goals" not in result.stdout:
            raise ValueError(f"expected a failed proof for {name}")


def check_imports(run, contracts):
    storage = ["get_contract_data", "has_contract_data", "put_contract_data"]
    for package, names in (("meter", storage), ("mirror", storage + ["call", "vec_new_from_linear_memory"])):
        artifact = contracts[package]
        source = run / f"{package}.lean"
        raw = subprocess.check_output([os.environ.get("SRBL_BIN", "srbl"), "host", "--json",
                                       "--wasm", run / artifact["path"], "--lean", source])
        (run / f"{package}-imports.json").write_bytes(raw)
        index = json.loads(raw)
        if (index["wasm_sha256"] != artifact["sha256"] or index["correspondence"] != "open"
                or sorted(r.get("name", "") for r in index["imports"]) != sorted(names)
                or index["model_references"] != len(names)):
            raise ValueError(f"unexpected host imports for {package}")
        subprocess.run(["lake", "env", "lean", "--root", run, source],
                       cwd=FIXTURE.parents[2], check=True, timeout=90)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    out = parser.parse_args().out.resolve()
    out.mkdir(parents=True)
    os.environ.update(CARGO_NET_OFFLINE="true", GIT_ALLOW_PROTOCOL="file", MATHLIB_NO_CACHE_ON_UPDATE="1")
    work = out / "work"
    subprocess.run([sys.executable, FIXTURE / "prepare.py", work], check=True)
    shutil.copyfile(FIXTURE / "observed.rs", work / "mirror/tests/observed.rs")
    shutil.copyfile(FIXTURE / "lean/LinkedHost.lean", work / "lean/LinkedHost.lean")
    with (work / "lean/lakefile.toml").open("a") as f:
        f.write('\n[[lean_lib]]\nname = "LinkedHost"\n')
    manifest = prepare_manifest(out)
    lock = json.loads((FIXTURE / "candidate.json").read_text())
    extra = json.loads((FIXTURE / "host-candidate.json").read_text())
    expected = {"LinkedHost." + name for name in CLAIMS}
    if set(extra["sha256"]) != expected or expected & lock["sha256"].keys() or lock["format"] != extra["format"]:
        raise ValueError("unexpected or overlapping host theorem pins")
    lock["sha256"].update(extra["sha256"])
    (out / "candidate.json").write_text(json.dumps(lock, indent=2) + "\n")
    run = out / "run"
    subprocess.run([os.environ.get("SRBL_BIN", "srbl"), "suite", "--workspace", work, "--manifest", manifest,
                    "--out", run, "--json"], check=True)
    report = json.loads((run / "composition.json").read_text())
    calls = report["observations"]["instances"]["calls"]
    if ([e["outcome"] for e in calls] != ["cap_rollback", "commit", "abort", "cap_rollback", "commit"]
            or len(set(calls[0]["ids"])) != 3 or any(e["ids"] != calls[0]["ids"] for e in calls)
            or any(a["after"] != b["before"] for a, b in zip(calls, calls[1:]))):
        raise ValueError("missing or inconsistent instance observations")
    check_imports(run, report["contracts"])
    negative_controls(out, work / "lean")


if __name__ == "__main__":
    main()
