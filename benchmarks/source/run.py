#!/usr/bin/env python3
"""Run the matched local source benchmarks, retaining the full expected denominator."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
import time

if __package__:
    from . import score
else:
    import score

from srbl_core.execution import CheckError, digest, require
from srbl_core.stages import _execute

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SUITES = ("corpus", "additional")
ERRORS = (CheckError, OSError, KeyError, TypeError, ValueError, subprocess.SubprocessError)


def save(path, data):
    with path.open("x") as stream:
        json.dump(data, stream, sort_keys=True, indent=2)
        stream.write("\n")


def invoke(command, folder, timeout):
    with (folder / "command.log").open("xb") as stream:
        return _execute(command, ROOT, stream, timeout)


def bench(name, out, srbl, jobs, repetitions, timeout, report_root=None):
    source = HERE / name
    manifest = source / "manifest.json"
    cases, pins, props = score.corpus(manifest)
    workspace = out / name
    records = []
    baseline = {}
    diagnostics = []
    if report_root:
        try:
            baseline, details = score.lusterna_run(report_root / name, props, pins)
            save(out / (name + "-lusterna.json"), dict(inputs=details, results=baseline))
        except ERRORS as error:
            diagnostics.append(f"Lusterna report unavailable: {error}")
    try:
        prepare = [sys.executable, source / "prepare.py", workspace]
        with (out / (name + "-prepare.log")).open("xb") as stream:
            require(_execute(prepare, ROOT, stream, timeout) == 0, "preparation failed")
        require(score.corpus(workspace / "manifest.json")[1] == pins, "prepared fixture changed")
        lock = digest(workspace / "contract/Cargo.lock")
    except ERRORS as error:
        diagnostics.append(f"Could not prepare {name}: {error}")
        lock = None

    for index in range(1, repetitions + 1):
        run = workspace / str(index)
        started = time.monotonic()
        result = dict(number=index)
        rows = {}
        if lock:
            command = [*srbl, "verify", "--auto", "--workspace", str(workspace / "contract"),
                       "--spec", str(workspace / "spec.json"), "--jobs", str(jobs),
                       "--require-coverage", "--out", str(run / "proofs"), "--json"]
            try:
                run.mkdir()
                result["exit_code"] = invoke(command, run, timeout)
                path = run / "proofs/source.json"
                candidate, inputs = score.srbl_run(path, cases, pins)
                require(inputs["lock"] == lock == digest(workspace / "contract/Cargo.lock"),
                        "unexpected lockfile")
                require(result["exit_code"] == inputs["exit_code"], "verifier process and report disagree")
                require(all(r.get("inputs", {}).get("source_json") != inputs["source_json"] for r in records),
                        "duplicate execution record")
                save(run / "score.json", score.score(manifest, path))
                result["inputs"] = inputs
                rows = candidate
            except ERRORS as error:
                result["diagnostic"] = str(error)
        else:
            result["diagnostic"] = "fixture unavailable"
        result.update(seconds=round(time.monotonic() - started, 3), summary=score.summarize(rows, cases),
                      cases={i: rows.get(i, dict(verdict="Missing")) for i in cases})
        records.append(result)
        print(f"{name} run {index} matched {result['summary']['expected_matches']}/{len(cases)}"
              f" in {result['seconds']} seconds", flush=True)

    per_case = []
    for ident, case in cases.items():
        observations = [r["cases"][ident] for r in records]
        ok = all(row["verdict"] == case["expected"] for row in observations)
        stable = len(records) > 1 and ok and all(row == observations[0] for row in observations)
        per_case.append(dict(id=ident, category=case["category"], expected=case["expected"],
                             matched_every_run=ok, reproducible=stable if len(records) > 1 else None,
                             lusterna=baseline.get(ident, dict(verdict="Missing"))))
    require_code = 1 if any(c["expected"] == "Refuted" for c in cases.values()) else 0
    evidence = [r.get("inputs", {}).get("evidence_sha256") for r in records]
    equal = all(evidence) and len(set(evidence)) == 1
    passed = (all(c["matched_every_run"] for c in per_case) and equal
              and all(r.get("exit_code") == require_code for r in records))
    return dict(name=name, corpus=pins, runs=records, cases=per_case, diagnostics=diagnostics,
                evidence_match=equal if repetitions > 1 else None, passed=passed,
                lusterna=score.summarize(baseline, cases))


def aggregate(suites):
    cases = [c for suite in suites for c in suite["cases"]]
    records = [r for s in suites for r in s["runs"]]
    outcomes = sum((Counter(r["summary"]["outcomes"]) for r in records), Counter())
    paired = [c for c in cases if c["lusterna"]["verdict"] not in ("Missing", "Skipped", "Not run")
              and c["matched_every_run"]]
    return dict(unique_cases=len(cases), matched_every_run=sum(c["matched_every_run"] for c in cases),
                reproducible=sum(c["reproducible"] is True for c in cases)
                if any(c["reproducible"] is not None for c in cases) else None,
                observations=sum(outcomes.values()), outcomes=dict(outcomes),
                matched=sum(r["summary"]["expected_matches"] for r in records),
                missing=outcomes["Missing"], invalid_credits=outcomes["Invalid"],
                contradictions=sum(len(r["summary"]["contradictions"]) for r in records),
                failed_runs=sum("diagnostic" in r for r in records),
                lusterna_executed=sum(s["lusterna"]["executed"] for s in suites),
                paired_with_matched_srbl=len(paired),
                report_agreement=sum(c["expected"] == c["lusterna"]["verdict"] for c in paired),
                passed=all(s["passed"] for s in suites))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--suite", action="append", choices=SUITES)
    parser.add_argument("--jobs", type=int, default=2, choices=range(1, 9), help="Proof workers per suite")
    parser.add_argument("--parallel", action="store_true", help="Run suites concurrently")
    parser.add_argument("--repetitions", type=int, default=2)
    parser.add_argument("--timeout", type=int, default=1800, help="Seconds per invocation")
    parser.add_argument("--reports", type=Path, help="Local Lusterna Cargo roots grouped by suite name")
    args = parser.parse_args()
    names = args.suite or SUITES
    if len(set(names)) != len(names) or min(args.timeout, args.repetitions) < 1:
        parser.error("supply unique suites and positive repetitions and timeout")
    out = args.out.resolve()
    os.environ.update(CARGO_NET_OFFLINE="true", GIT_ALLOW_PROTOCOL="file", MATHLIB_NO_CACHE_ON_UPDATE="1",
                      SRBL_HOME=str(ROOT))
    for key in ("CARGO_TARGET_DIR", "PYTHONPATH", "SRBL_LIVE_PROVIDER"):
        os.environ.pop(key, None)
    srbl = [os.environ["SRBL_BIN"]] if os.environ.get("SRBL_BIN") else [sys.executable, str(ROOT / "cli/srbl.py")]
    try:
        out.mkdir(parents=True)
        with ThreadPoolExecutor(max_workers=len(names) if args.parallel else 1) as pool:
            suites = list(pool.map(lambda name: bench(name, out, srbl, args.jobs, args.repetitions,
                                                      args.timeout, args.reports), names))
        report = dict(format="srbl-matched-runs-v1", runner_sha256=digest(Path(__file__)),
                      scorer_sha256=digest(HERE / "score.py"), jobs=args.jobs, parallel=args.parallel,
                      repetitions=args.repetitions, timeout=args.timeout, cli=srbl,
                      scope="Local replay evidence. Lusterna observations are report-only.",
                      suites=suites, summary=aggregate(suites))
        save(out / "summary.json", report)
    except ERRORS as error:
        parser.error(str(error))
    print(json.dumps(report["summary"], sort_keys=True))
    return int(not report["summary"]["passed"])


if __name__ == "__main__":
    sys.exit(main())
