#!/usr/bin/env python3
"""Run the frozen qualification matrix and archive local proof artifacts."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from benchmarks.qualification import prepare, score
from srbl_core.execution import digest, require
from srbl_core.evidence import fingerprint
from srbl_core.stages import _execute


def external(report, folder, workspace, pins):
    """Import only the benchmarked files, leaving provider logs in the original run."""
    archive = folder / "report"
    for name in ("src/lib.rs", "lusterna/lusterna.json", "lusterna/properties.json", "lusterna/report.md"):
        target = archive / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(report / name, target)
    props = score.source.index(score.read(workspace / "lusterna.json")["properties"])
    _, artifacts = score.source.lusterna_run(archive, props, {"source": pins["contract/src/lib.rs"]})
    return fingerprint(artifacts)


def execute(folder, workspace, previous, mode, number, project, pins, args, cli):
    folder.mkdir(parents=True)
    provider = "offline" if mode == "offline" else args.provider
    meta = dict(project=project, mode=mode, trial=number, inputs=fingerprint(pins))
    started = time.monotonic()
    try:
        require(score.inputs(workspace) == pins, "fixture changed before execution")
        if mode == "lusterna":
            require(args.reports is not None, "no local Lusterna reports supplied")
            report = args.reports / str(number) / project
            meta["report_sha256"] = external(report, folder, workspace, pins)
        else:
            require(provider is not None, "provider unavailable")
            meta["provider"] = provider
            command = [*cli, "run", "--workspace", workspace / "contract", "--spec", workspace / "spec.json",
                       "--mode", mode, "--provider", provider, "--jobs", args.jobs, "--attempts", args.attempts,
                       "--budget", args.budget, "--timeout", args.request_timeout, "--max-requests", args.max_requests,
                       "--out", folder / "proofs", "--require-coverage", "--auto-repair", "--json"]
            if mode != "offline":
                command += ["--independent-judge"]
            if provider == "recorded":
                path = args.responses / str(number) / (project + ".json")
                meta["responses_sha256"] = digest(path)
                command += ["--responses", path]
            elif provider == "claude":
                command += ["--synthetic-root", workspace]
                if args.provider_max_usd is not None:
                    command += ["--provider-max-usd", args.provider_max_usd]
            if previous:
                command += ["--previous", previous / "proofs"]
            meta["command"] = list(map(str, command))
            with (folder / "command.log").open("xb") as stream:
                meta["exit_code"] = _execute(meta["command"], score.ROOT, stream, args.timeout)
            meta["report_sha256"] = digest(folder / "proofs/hybrid.json")
        require(score.inputs(workspace) == pins, "fixture changed during execution")
    except (*score.ERRORS, subprocess.SubprocessError) as error:
        meta["diagnostic"] = str(error)
    meta["seconds"] = round(time.monotonic() - started, 3)
    score.save(folder / "trial.json", meta)
    print(f"{project} {mode} {folder.name} {meta['seconds']}s "
          f"{meta.get('diagnostic', meta.get('exit_code', 'imported'))}", flush=True)


def bench(project, args, cli):
    key = project["id"]
    workspace = args.out / "inputs" / key
    prepare.materialize(workspace, project)
    pins = score.inputs(workspace)
    for mode in args.mode:
        if mode == "lusterna" and project["scope"] != "matched":
            continue
        base = args.out / key / mode
        for number in range(1, args.trials + 1):
            folder = base / str(number)
            execute(folder, workspace, None, mode, number, key, pins, args, cli)
        if args.incremental and mode != "lusterna":
            execute(base / "incremental", workspace, base / "1", mode, 1, key, pins, args, cli)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--mode", action="append", choices=score.MODES)
    parser.add_argument("--projects", nargs="+", help="Only these frozen project IDs")
    parser.add_argument("--trials", type=int, default=3)
    parser.add_argument("--workers", type=int, default=1, help="Projects in parallel")
    parser.add_argument("--jobs", type=int, choices=range(1, 25), default=2, help="Proof workers per project")
    parser.add_argument("--timeout", type=int, default=1800, help="Wall seconds per invocation")
    parser.add_argument("--request-timeout", type=int, default=120, help="Seconds per provider request")
    parser.add_argument("--budget", type=int, default=600, help="Provider seconds per invocation")
    parser.add_argument("--attempts", type=int, default=2)
    parser.add_argument("--max-requests", type=int, default=32)
    parser.add_argument("--incremental", action="store_true", help="Also recheck using the first trial's cache")
    parser.add_argument("--provider", choices=("recorded", "claude"))
    parser.add_argument("--provider-max-usd", type=float, help="Claude subscription usage estimate cap per run")
    parser.add_argument("--responses", type=Path, help="Recorded response lists grouped by trial and project")
    parser.add_argument("--reports", type=Path, help="Local Lusterna outputs grouped by trial and project")
    args = parser.parse_args()
    args.mode = args.mode or list(score.MODES)
    args.out = args.out.resolve()
    if args.responses:
        args.responses = args.responses.resolve()
    if (args.provider == "recorded") != bool(args.responses):
        parser.error("--responses and --provider recorded must be used together")
    if args.provider_max_usd is not None and (args.provider != "claude" or
                                              not 0 < args.provider_max_usd < float("inf")):
        parser.error("--provider-max-usd requires claude and a positive finite estimate cap")
    if len(set(args.mode)) != len(args.mode) or min(args.trials, args.workers, args.timeout, args.request_timeout,
                                                    args.budget, args.attempts, args.max_requests) < 1:
        parser.error("use distinct modes and positive limits")
    os.environ.update(CARGO_NET_OFFLINE="true", GIT_ALLOW_PROTOCOL="file", MATHLIB_NO_CACHE_ON_UPDATE="1",
                      SRBL_HOME=str(score.ROOT))
    for key in ("CARGO_TARGET_DIR", "PYTHONPATH", "SRBL_LIVE_PROVIDER"):
        os.environ.pop(key, None)
    cli = [os.environ["SRBL_BIN"]] if os.environ.get("SRBL_BIN") else [sys.executable, str(score.ROOT / "cli/srbl.py")]
    try:
        manifest = prepare.manifest()
        projects = score.source.index(manifest["projects"])
        selected = args.projects or list(projects)
        require(len(set(selected)) == len(selected) and set(selected) <= projects.keys(), "invalid project IDs")
        args.out.mkdir(parents=True)
        score.save(args.out / "config.json", dict(
            format="srbl-qualification-config-v1", corpus=fingerprint(manifest), runner_sha256=digest(Path(__file__)),
            cli=cli, modes=args.mode, projects=selected, trials=args.trials, incremental=args.incremental,
            workers=args.workers, jobs=args.jobs, timeout=args.timeout, provider=args.provider,
            budget=args.budget, attempts=args.attempts, max_requests=args.max_requests,
            request_timeout=args.request_timeout, provider_max_usd=args.provider_max_usd))
        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            list(pool.map(lambda key: bench(projects[key], args, cli), selected))
        result = score.score(args.out)
        score.save(args.out / "summary.json", result)
    except score.ERRORS as error:
        parser.error(str(error))
    print(json.dumps(result["summary"], sort_keys=True))
    return score.exit_code(result)


if __name__ == "__main__":
    sys.exit(main())
