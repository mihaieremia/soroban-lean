"""Measure offline source verification and reject comparisons with changed proof evidence."""
import argparse
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / "cli")]
from benchmarks.source.corpus.prepare import prepare
from srbl_core.evidence import fingerprint
from srbl_core.hybrid import _comparison


def check(report, expected):
    rows = report["obligations"]
    if (report["exit_code"] or report["status"] != "satisfied" or report["provider"]["requests"]
            or len(rows) != len(expected) or {r["id"] for r in rows} != expected):
        raise ValueError("unexpected verdict, provider use or requirement coverage")
    for row in rows:
        if row["status"] != "proved" or row["replay"] != "passed" or len(row["checks"]) != 1:
            raise ValueError(f"unverified requirement {row['id']}")
        proof = row["checks"][0]
        if (proof["status"] != "proved_under_assumptions" or proof["replay"] != "passed"
                or not all(proof[k] for k in ("root", "statement_sha256", "proof_sha256", "frozen_sha256"))):
            raise ValueError(f"incomplete proof for {row['id']}")
    return fingerprint(_comparison(report))


def invoke(command, fixture, out, env, expected):
    args = [*command, "run", "--mode", "offline", "--workspace", str(fixture / "contract"),
            "--spec", str(fixture / "spec.json"), "--out", str(out), "--json"]
    with out.with_suffix(".json").open("w") as stream:
        cpu = os.times()
        start = time.perf_counter()
        subprocess.run(args, cwd=ROOT, env=env, stdout=stream, check=True)
        elapsed = time.perf_counter() - start
        after = os.times()
    report = json.loads(out.with_suffix(".json").read_bytes())
    session = json.loads((out / "hybrid-session.json").read_bytes())
    return dict(name=out.name, seconds=round(elapsed, 3), jobs=session["config"]["jobs"],
                child_cpu_seconds=round(after.children_user + after.children_system
                                        - cpu.children_user - cpu.children_system, 3),
                evidence=check(report, expected))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="Fresh working directory")
    parser.add_argument("--baseline", type=Path, help="Installed baseline srbl executable")
    parser.add_argument("--candidate", type=Path, help="Installed candidate (default checkout CLI)")
    parser.add_argument("--trials", type=int, default=3)
    args = parser.parse_args()
    if args.trials < 1:
        parser.error("--trials must be positive")
    out = args.out.resolve()
    out.mkdir(parents=True)
    env = dict(os.environ, SRBL_HOME=str(ROOT), CARGO_NET_OFFLINE="true",
               GIT_ALLOW_PROTOCOL="file", MATHLIB_NO_CACHE_ON_UPDATE="1")
    env.pop("PYTHONPATH", None)
    env.pop("CARGO_TARGET_DIR", None)
    env.setdefault("CARGO_BUILD_JOBS", "3")
    env.setdefault("LEAN_NUM_THREADS", "2")
    fixture = out / "market"
    prepare(fixture)
    expected = {c["id"] for c in json.loads((fixture / "manifest.json").read_bytes())["cases"]}
    commands = {"candidate": [str(args.candidate.resolve())] if args.candidate
                else [sys.executable, str(ROOT / "cli/srbl.py")]}
    if args.baseline:
        commands["baseline"] = [str(args.baseline.resolve())]
    runs = []
    results = dict(commands=commands, runs=runs, threads=env["LEAN_NUM_THREADS"],
                   cargo_jobs=env["CARGO_BUILD_JOBS"])
    for i in range(args.trials + 1):
        for key in sorted(commands, reverse=bool(i % 2)):
            if not i and runs:
                continue  # Prime the shared Cargo target once. All proof trees are fresh.
            run = invoke(commands[key], fixture, out / f"{key}-{i}", env, expected)
            if runs and run["evidence"] != runs[0]["evidence"]:
                raise ValueError(f"verification changed in {run['name']}")
            runs.append(dict(run, variant=key, warm=bool(i)))
            print(json.dumps(runs[-1]), flush=True)
    medians = {k: statistics.median(r["seconds"] for r in runs if r["warm"] and r["variant"] == k)
               for k in commands}
    results["warm_median_seconds"] = medians
    if args.baseline:
        results["reduction_percent"] = round(100 * (1 - medians["candidate"] / medians["baseline"]), 2)
    (out / "summary.json").write_text(json.dumps(results, indent=2) + "\n")
    print(medians)


if __name__ == "__main__":
    main()
