"""Reproduce the v1 consumer baseline using only a local wheel and primed dependencies."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import time
import venv

ROOT = Path(__file__).resolve().parents[2]
FIXTURES = ROOT / "tests/fixtures/baseline"
REV = "c986c6be6bb3c4027ff7955de0eec63774e903a3"
CASES = {
    "fee": ("fee-split", "exact-fee.json"),
    "storage": ("storage-contract", "srbl.json"),
    "counters": ("two-contract", "suite.json"),
}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def save(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n")


def shell(*args, cwd):
    subprocess.run(args, cwd=cwd, check=True, stdout=sys.stderr)


def snapshot(name, run):
    checkout = run / "checkout"
    shell("git", "clone", "-q", "--local", "--no-checkout", ROOT, checkout, cwd=run)
    shell("git", "checkout", "-q", "--detach", REV, cwd=checkout)
    folder, file = CASES[name]
    project = checkout / "examples" / folder
    lock = (FIXTURES / "fee.lock").read_bytes()
    if name != "fee":
        lock = subprocess.check_output(["patch", "-s", "-o", "-", FIXTURES / "fee.lock",
                                        FIXTURES / f"{name}.patch"], cwd=run)
    if name == "counters":
        (project / "Cargo.lock").write_bytes(lock)
    else:
        (project / "contract/Cargo.lock").write_bytes(lock)
        (project / "aeneas/Cargo.lock").write_bytes((FIXTURES / f"{name}-audit.lock").read_bytes())
        cache = project / "lean/.lake/packages"
        cache.parent.mkdir()
        cache.symlink_to((ROOT / "examples/fee-split/lean/.lake/packages").resolve(strict=True))
    return project / file


def invoke(out, bin_path, *args):
    out.mkdir()
    started = time.monotonic()
    with (out / "stderr.log").open("w") as err, (out / "stdout.json").open("w") as stdout:
        proc = subprocess.run([bin_path, *args, "--json"], cwd=out, stdout=stdout, stderr=err)
    save(out / "process.json", {"seconds": round(time.monotonic() - started, 3), "exit": proc.returncode,
                                "argv": [str(a) for a in args]})
    print(out.name, proc.returncode, out, file=sys.stderr, flush=True)


def exercise(name, directory, bin_path):
    run = directory / name
    run.mkdir()
    manifest = snapshot(name, run)
    project = manifest.parent
    args = ["suite", "--workspace", project] if name == "counters" else ["verify", "--require-coverage"]
    for phase in ("cold", "warm"):
        out = run / phase
        invoke(out, bin_path, *args, "--manifest", manifest, "--out", out / "artifacts")


def run(directory, wheel, jobs):
    if directory.is_relative_to(ROOT):
        raise SystemExit("Use a new --out directory outside this checkout")
    directory.mkdir(parents=True)
    for key in ("PYTHONPATH", "PYTHONHOME", "CARGO_TARGET_DIR", "LEAN_PATH", "LEAN_SRC_PATH"):
        os.environ.pop(key, None)
    os.environ.update(CARGO_NET_OFFLINE="true", MATHLIB_NO_CACHE_ON_UPDATE="1", PYTHONNOUSERSITE="1")
    env = directory / "venv"
    venv.create(env, with_pip=True)
    shell(env / "bin/python", "-m", "pip", "install", "--no-index", "--no-deps", wheel, cwd=directory)
    bin_path = env / "bin/srbl"
    save(directory / "wheel.json", {"sha256": digest(wheel), "bytes": wheel.stat().st_size,
                                     "filename": wheel.name, "jobs": jobs})
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        futures = [pool.submit(exercise, name, directory, bin_path) for name in CASES]
        for future in futures:
            future.result()


def negatives(directory, bin_path):
    """The historic status-1 result is distinct from a status-2 parser error."""
    for case in ("bad-version", "unknown-field", "missing-transition", "empty", "build-failure"):
        project = directory / "negative" / case
        project.mkdir(parents=True)
        fee = directory / "fee/checkout/examples/fee-split/exact-fee.json"
        storage = directory / "storage/checkout/examples/storage-contract/srbl.json"
        spec = json.loads((storage if case == "missing-transition" else fee).read_text())
        if case == "bad-version":
            spec["version"] = 2
        if case == "unknown-field":
            spec["unexpected"] = True
        if case == "missing-transition":
            invariant = next(p for p in spec["properties"] if p["kind"] == "invariant")
            del invariant["preservation"]["get_limit"]
        if case == "empty":
            spec["properties"] = []
        if case == "build-failure":
            # Preserve a valid manifest and statement lock but leave out the Rust crate.
            lock = project / spec["statement_lock"]
            lock.parent.mkdir()
            lock.write_bytes((fee.parent / spec["statement_lock"]).read_bytes())
            (project / "lean").mkdir()
            (project / "lean/lean-toolchain").write_bytes((fee.parent / "lean/lean-toolchain").read_bytes())
        manifest = project / "srbl.json"
        save(manifest, spec)
        out = project / "attempt"
        invoke(out, bin_path, "verify", "--manifest", manifest, "--out", out / "artifacts")


def load(path):
    return json.loads(path.read_text())


def check(condition, message):
    if not condition:
        raise ValueError(message)


def read_v1(report, project, manifest, name):
    """Check fields used by v1 consumers independently of the wheel's Python helpers."""
    spec = load(manifest)
    check(report["version"] == 1 and report["manifest_sha256"] == digest(manifest), "wrong manifest")
    check(report["source"] == {"commit": REV, "dirty": False}, "unexpected source")
    check(report["assumptions"] == spec["assumptions"], "assumptions changed")
    lock = project / spec["statement_lock"]
    check(report["theorem_type_sha256"] == load(lock)["sha256"], "theorem lock mismatch")
    if name == "counters":
        expected = {key: {**v, "status": "checks_passed"} for key, v in spec["properties"].items()}
        check(report["extraction_regeneration"] == "not_run", "unexpected suite scope")
        check(report["regressions"]["sync_calls"]["status"] == "passed", "missing regression")
    else:
        expected = [{**p, "status": "lean_checked"} for p in spec["properties"]]
        check(not report["unmapped_endpoints"] and all(not row["unclassified_endpoints"]
              for row in report["invariants"].values()), "incomplete endpoint mapping")
    check(report["properties"] == expected, "property mapping changed")


def measure(directory, name, out, negative=False):
    row = {"case": name, "phase": out.name, "ok": False, "stages": 0, "failed_stages": []}
    try:
        process = load(out / "process.json")
        row.update(seconds=process["seconds"], exit=process["exit"])
        artifacts = out / "artifacts"
        row["artifact_bytes"] = sum(p.stat().st_size for p in artifacts.rglob("*") if p.is_file())
        path = artifacts / "report.json"
        if path.exists():
            report = load(path)
            row.update(report_sha256=digest(path), stages=len(report["stages"]),
                       failed_stages=[s["name"] for s in report["stages"] if s["status"] != "passed"])
        result = load(out / "stdout.json")
        row["stdout"] = json.loads(json.dumps(result).replace(str(directory) + "/", ""))
        if "report" in result:
            check(Path(result["report"]) == path and path.is_file(), "incorrect report location")
        if negative:
            expected = load(FIXTURES / "errors.json")[name]
            check(row["exit"] == expected["exit"] and row["stdout"] == expected["stdout"],
                  "v1 diagnostic changed")
            check(row["failed_stages"] == expected["failed_stages"], "failure stage changed")
        else:
            status = "checks_passed" if name == "counters" else "passed"
            check(row["exit"] == 0 and result == {"status": status, "report": str(path)}, "v1 result changed")
            check(report["status"] == status and row["stages"] and not row["failed_stages"], "stage failure")
            folder, file = CASES[name]
            project = directory / name / "checkout/examples" / folder
            manifest = project / file
            read_v1(report, project, manifest, name)
            frozen = load(FIXTURES / f"{name}.v1.json")
            read_v1(frozen, project, manifest, name)
            check({k: v for k, v in report.items() if k != "tools"} ==
                  {k: v for k, v in frozen.items() if k != "tools"}, "v1 report changed")
            if name == "counters":
                binaries = {k: artifacts / v["path"] for k, v in report["contracts"].items()}
                hashes = {k: v["sha256"] for k, v in report["contracts"].items()}
            else:
                binary = project / load(manifest)["wasm"]
                binaries, hashes = {name: binary}, {name: report["wasm_sha256"]}
                row["review"] = load(artifacts / "evidence.json")["status"]
                check(row["review"] == "review_required", "unexpected review disposition")
            row["wasm_bytes"] = {k: p.stat().st_size for k, p in binaries.items()}
            row["wasm_sha256"] = {k: digest(p) for k, p in binaries.items()}
            check(row["wasm_sha256"] == hashes, "actual binary differs from report")
        row["ok"] = True
    except (OSError, KeyError, TypeError, ValueError) as error:
        row["error"] = str(error)
    return row


def summarize(directory):
    rows = [measure(directory, name, directory / name / phase)
            for name in CASES for phase in ("cold", "warm")]
    rows.extend(measure(directory, name, directory / "negative" / name / "attempt", True)
                for name in load(FIXTURES / "errors.json"))
    locks = {}
    for name, (folder, file) in CASES.items():
        project = directory / name / "checkout/examples" / folder
        files = [load(project / file)["statement_lock"], "lean/lake-manifest.json"]
        files.extend(["Cargo.lock"] if name == "counters" else ["contract/Cargo.lock", "aeneas/Cargo.lock"])
        locks[name] = {p: digest(project / p) for p in files}
    summary = {"format": "srbl-baseline-v1", "revision": REV, "wheel": load(directory / "wheel.json"),
               "doctor": load(directory / "doctor/stdout.json"), "locks": locks, "attempts": rows,
               "totals": {"attempts": len(rows), "unexpected": sum(not r["ok"] for r in rows),
                          "nonzero": sum(r.get("exit") != 0 for r in rows),
                          "stages": sum(r["stages"] for r in rows),
                          "failed_stages": sum(len(r["failed_stages"]) for r in rows)}}
    save(directory / "summary.json", summary)
    print(json.dumps(summary["totals"]))
    return int(summary["totals"]["unexpected"] > 0 or load(directory / "doctor/process.json")["exit"] != 0
               or locks != load(FIXTURES / "summary.json")["locks"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wheel", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--jobs", type=int, choices=range(1, 4), default=1)
    args = parser.parse_args()
    directory = args.out.resolve()
    run(directory, args.wheel.resolve(strict=True), args.jobs)
    binary = directory / "venv/bin/srbl"
    invoke(directory / "doctor", binary, "doctor", "--manifest",
           directory / "fee/checkout/examples/fee-split/exact-fee.json")
    negatives(directory, binary)
    sys.exit(summarize(directory))
