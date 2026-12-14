#!/usr/bin/env python3
"""Differential gate for the LLBC effect extractor against the text reader.

Runs `srbl repo` on every corpus twice, offline and isolated like run_evals:
once with the text reader (the default) and once with `--effects llbc`. For
every endpoint it reports the effects each found, the drafts and their
statuses, the storage-inference status and the differences, and flags every
endpoint where the LLBC arm loses something the text arm had:

- a weaker storage-inference status,
- a draft operation the text arm settled (checked or refuted) that LLBC did
  not settle as strongly,
- any text effect missing from the LLBC effects.

The report is the merge gate: exit 0 only when nothing is lost. While the
wheel under test has no `--effects llbc`, the LLBC arm is a stub that
reports nothing, so every endpoint with a text result is flagged.

    python3 cli/evals/llbc_diff.py --suite public --out /tmp/llbc-diff
    python3 cli/evals/llbc_diff.py --suite private --out ~/.srbl-private-evals/results/llbc-diff-1

Corpora: public = every public eval case; private = case files in
$SRBL_PRIVATE_EVALS/llbc-diff/corpora, whose outputs must stay outside the
repository.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import venv

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import run_evals as ev  # noqa: E402

REPORT_FORMAT = "srbl-llbc-diff-v1"
ARMS = ("text", "llbc")
ARM_FLAGS = {"text": [], "llbc": ["--effects", "llbc"]}
# Storage inference statuses, strongest first.
STATUS_RANK = {s: i for i, s in enumerate((
    "drafted", "no_supported_update", "unsupported_or_mismatched_signature", "unsupported_effects",
    "invalid_abi", "unresolved_source"))}
SETTLED = ("checked_under_model", "refuted_under_model", "proved", "refuted", "checked")
CORPUS_KEYS = {"format", "id", "description", "source", "toolchain", "command", "timeout_seconds", "tags"}


# ---------------------------------------------------------------- corpora

def corpus_root():
    return ev.private_root() / "llbc-diff" / "corpora"


def load_corpus(path):
    data = json.loads(path.read_text())
    ev.need(isinstance(data, dict) and data.get("format") == ev.CASE_FORMAT, f"{path.name}: expected {ev.CASE_FORMAT}")
    ev.need(set(data) <= CORPUS_KEYS | ev.CASE_KEYS, f"{path.name}: unknown keys")
    ev.need(isinstance(data.get("command"), list) and data["command"][:1] == ["repo"],
            f"{path.name}: command must start with repo")
    ev.need(data.get("source", {}).get("kind") in ("path", "git"), f"{path.name}: source kind must be path or git")
    data["_file"], data["_suite"] = path, "private"
    return data


def cases(suite, wanted):
    out = []
    if suite in ("public", "all"):
        public = ev.discover("public", set())  # every non-manual case
        names = {c["id"] for c in public}
        for w in wanted:
            if w not in names:  # a manual case runs only when named
                try:
                    public += ev.discover("public", {w})
                except ev.EvalError:
                    pass
        out += [c for c in public if c["command"][:1] == ["repo"]]
    if suite in ("private", "all"):
        folder = corpus_root()
        ev.need(not ev.inside_repo(folder), "private corpora must live outside the repository")
        ev.need(folder.is_dir(), f"no corpus directory at {folder}")
        out += [load_corpus(p) for p in sorted(folder.glob("*.json"))]
    if wanted:
        missing = set(wanted) - {c["id"] for c in out}
        ev.need(not missing, f"unknown case: {sorted(missing)}")
        out = [c for c in out if c["id"] in wanted]
    ev.need(out, "no cases selected")
    return out


# ---------------------------------------------------------------- runs

def supports_llbc(bindir, env):
    proc = subprocess.run([bindir / "srbl", "repo", "--help"], env=env, capture_output=True, text=True)
    return "--effects" in proc.stdout


def _make_venv(venv_dir, wheel):
    venv.create(venv_dir, with_pip=True, symlinks=True)
    bindir = venv_dir / "bin"
    subprocess.run([bindir / "python", "-I", "-m", "pip", "--isolated", "install", "--no-index", "--no-deps",
                    "--quiet", wheel], check=True, capture_output=True)
    return bindir


def run_arm(case, arm, ctx):
    """One isolated `srbl repo` run, kept under out/work, and its collected result."""
    work = ctx["out"] / "work" / arm / case["id"]
    if work.exists():
        shutil.rmtree(work)
    (work / "tmp").mkdir(parents=True)
    workspace = work / "root" / "ws"
    ev.materialize(case, workspace)
    bindir = ctx.get("bindir") or _make_venv(work / "venv", ctx["wheel"])
    env = ev.case_env(case, "offline", work, ctx["library"], bindir)
    if ctx.get("scan_cache"):
        env["SRBL_SCAN_CACHE_DIR"] = str(ctx["scan_cache"])
    if arm == "llbc" and not supports_llbc(bindir, env):
        return dict(arm=arm, stub="the wheel under test has no `srbl repo --effects`", endpoints={})
    run_dir = work / "run"
    argv = [str(bindir / "srbl"), *case["command"], "--workspace", str(workspace), "--soroban-lean",
            str(ctx["library"]), "--out", str(run_dir), "--json", "--mode", "offline", "--provider", "offline",
            *ARM_FLAGS[arm]]
    with (work / "srbl.stdout.json").open("w") as out, (work / "srbl.stderr.log").open("w") as err:
        proc = subprocess.run(argv, cwd=work, env=env, stdout=out, stderr=err,
                              timeout=case.get("timeout_seconds", 1800))
    result = collect(run_dir)
    result.update(arm=arm, exit_code=proc.returncode)
    effects = None
    if arm == "text" and (run_dir / "scan" / "report.json").is_file():
        dump = work / "effects.json"
        proc = subprocess.run([bindir / "python", "-I", HERE / "llbc_effects_dump.py", "--arm", "text", run_dir, dump],
                              cwd=work, env=env, capture_output=True, text=True, timeout=3600)
        if proc.returncode == 0:
            effects = json.loads(dump.read_text())["endpoints"]
        else:
            result["effects_error"] = proc.stderr[-2000:]
    elif arm == "llbc":
        if (run_dir / "effects-llbc.json").is_file() or (run_dir / "scan" / "report.json").is_file():
            dump = work / "effects-llbc-dump.json"
            proc = subprocess.run([bindir / "python", "-I", HERE / "llbc_effects_dump.py", "--arm", "llbc", run_dir, dump],
                                  cwd=work, env=env, capture_output=True, text=True, timeout=3600)
            if proc.returncode == 0:
                effects = json.loads(dump.read_text())["endpoints"]
            else:
                result["effects_error"] = proc.stderr[-2000:]
        else:
            effects = llbc_effects(run_dir)
    if effects is not None:
        for target, eff_row in effects.items():
            row = result["endpoints"].setdefault(target, dict(status=None, drafts=[], diagnostics=[]))
            row["effects"] = eff_row.get("effects")
            if arm == "llbc":
                if eff_row.get("llbc_status") is not None:
                    row["llbc_status"] = eff_row.get("llbc_status")
                if eff_row.get("llbc_issues"):
                    row["llbc_issues"] = eff_row.get("llbc_issues")
    else:
        for row in result["endpoints"].values():
            row["effects"] = None
    if not ctx.get("keep_work"):
        for sub in ("root", "venv", "tmp"):
            shutil.rmtree(work / sub, ignore_errors=True)
        shutil.rmtree(run_dir / "scan", ignore_errors=True)
    return result


def llbc_effects(run_dir):
    """The LLBC extractor's effects per endpoint, mapped to the dump's records. Wired per SPEC.md."""
    path = run_dir / "effects.json"
    if not path.is_file():
        return None
    data = json.loads(path.read_text())
    ev.need(data.get("format") == "srbl-effects-dump-v1", "LLBC effects: unknown format (see SPEC.md)")
    return data["endpoints"]


def collect(run_dir):
    """Per endpoint: storage-inference status and every state draft with its status."""
    repo_path = run_dir / "repository.json"
    if not repo_path.is_file():
        return dict(error="no repository.json", endpoints={})
    repo = json.loads(repo_path.read_text())
    endpoints = {}
    for target, detail in (repo.get("storage_inference") or {}).items():
        endpoints[target] = dict(status=detail.get("status"), drafts=[],
                                 diagnostics=[str(d)[:300] for d in detail.get("diagnostics", [])][:6])
    accounting = {o["id"]: o for o in (repo.get("accounting") or {}).get("obligations", []) if isinstance(o, dict)}
    for rec in repo.get("advisory", []) + repo.get("requirements", []):
        if not str(rec.get("id", "")).startswith("state-"):
            continue
        predicate = accounting.get(rec["id"], {}).get("predicate")
        operation = (predicate.get("operation") if isinstance(predicate, dict) else None) or rec["id"].split("-")[1]
        for target in rec.get("entrypoints", []):
            row = endpoints.setdefault(target, dict(status=None, drafts=[], diagnostics=[]))
            row["drafts"].append(dict(id=rec["id"], operation=operation, status=rec.get("status"),
                                      description=str(rec.get("description", ""))[:200]))
    out = dict(endpoints=endpoints)
    if isinstance(repo.get("llbc_effects"), dict):
        out["llbc_differential"] = repo["llbc_effects"]
    return out


# ---------------------------------------------------------------- diff

def _effect_key(e):
    return json.dumps(e, sort_keys=True)


def diff_endpoint(text, llbc):
    """What LLBC lost and gained against the text reader, for one endpoint."""
    lost, gained = [], []
    if llbc is None:
        return dict(lost=["no LLBC result"], gained=[]) if text and (
            text.get("status") or text.get("drafts") or text.get("effects")) else dict(lost=[], gained=[])
    ts, ls = text.get("status"), llbc.get("status")
    if ts in STATUS_RANK and STATUS_RANK[ts] < STATUS_RANK.get(ls, len(STATUS_RANK)):
        lost.append(f"status {ts} -> {ls}")
    elif ls in STATUS_RANK and STATUS_RANK[ls] < STATUS_RANK.get(ts, len(STATUS_RANK)):
        gained.append(f"status {ts} -> {ls}")
    strength = lambda s: 2 if s in SETTLED else 1 if s else 0  # noqa: E731
    best = lambda rows: {op: max(strength(r["status"]) for r in rows if r["operation"] == op)  # noqa: E731
                         for op in {r["operation"] for r in rows}}
    tb, lb = best(text.get("drafts", [])), best(llbc.get("drafts", []))
    for op, s in sorted(tb.items()):
        if lb.get(op, 0) < s:
            lost.append(f"draft {op} {'settled' if s == 2 else 'open'} -> "
                        f"{'missing' if op not in lb else 'open'}")
    for op, s in sorted(lb.items()):
        if tb.get(op, 0) < s:
            gained.append(f"draft {op}")
    te, le = text.get("effects"), llbc.get("effects")
    if te:
        if le is None:
            lost.append("no LLBC effects")
        else:
            missing = Counter(map(_effect_key, te)) - Counter(map(_effect_key, le))
            lost += [f"effect {k}" for k in sorted(missing.elements())]
            extra = Counter(map(_effect_key, le)) - Counter(map(_effect_key, te))
            gained += [f"effect {k}" for k in sorted(extra.elements())]
    return dict(lost=lost, gained=gained)


def compare(text_run, llbc_run):
    rows = {}
    targets = sorted(set(text_run["endpoints"]) | set(llbc_run.get("endpoints", {})))
    stub = llbc_run.get("stub")
    for target in targets:
        t = text_run["endpoints"].get(target, {})
        l = None if stub else llbc_run["endpoints"].get(target)
        row = dict(text=t, llbc=l, **diff_endpoint(t, l))
        if isinstance(l, dict) and l.get("llbc_issues"):
            row["llbc_issues"] = l["llbc_issues"]
        rows[target] = row
    return rows


# ---------------------------------------------------------------- report

def summarize(results):
    cases_out, total_lost = [], 0
    for case_id, r in sorted(results.items()):
        rows = r.get("endpoints", {})
        lost = sum(1 for x in rows.values() if x["lost"])
        total_lost += lost
        cases_out.append(dict(
            case=case_id, endpoints=len(rows), lost_endpoints=lost,
            gained_endpoints=sum(1 for x in rows.values() if x["gained"]),
            text_drafted=sum(1 for x in rows.values() if (x["text"] or {}).get("status") == "drafted"),
            llbc_drafted=sum(1 for x in rows.values() if (x["llbc"] or {}).get("status") == "drafted"),
            llbc=r.get("llbc_note", "ran"), error=r.get("error")))
    return dict(format=REPORT_FORMAT, cases=cases_out, lost_endpoints=total_lost,
                exit_code=0 if total_lost == 0 and all(not c["error"] for c in cases_out) else 1)


def markdown(summary, results):
    lines = ["# LLBC effect extractor: differential against the text reader", "",
             "| Case | Endpoints | Lost | Gained | Text drafted | LLBC drafted | LLBC arm |",
             "|---|---:|---:|---:|---:|---:|---|"]
    for c in summary["cases"]:
        lines.append(f"| {c['case']} | {c['endpoints']} | {c['lost_endpoints']} | {c['gained_endpoints']} | "
                     f"{c['text_drafted']} | {c['llbc_drafted']} | {c['error'] or c['llbc']} |")
    lines += ["", f"Endpoints with a loss: {summary['lost_endpoints']}. Gate: "
              f"{'PASS' if summary['exit_code'] == 0 else 'FAIL'}.", ""]
    for case_id, r in sorted(results.items()):
        lost = {t: x for t, x in r.get("endpoints", {}).items() if x["lost"]}
        if not lost:
            continue
        lines += [f"## {case_id}: lost", ""]
        for t, x in sorted(lost.items())[:200]:
            issues = f" [issues: {', '.join(x['llbc_issues'][:3])}]" if x.get("llbc_issues") else ""
            lines.append(f"- `{t}`: " + "; ".join(x["lost"][:6]) + (" …" if len(x["lost"]) > 6 else "") + issues)
        lines.append("")
    return "\n".join(lines)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--suite", choices=("public", "private", "all"), default="public")
    parser.add_argument("--case", action="append", default=[])
    parser.add_argument("--wheel", type=Path)
    parser.add_argument("--allow-dirty", action="store_true")
    parser.add_argument("--cache", type=Path, default=Path("~/.cache/srbl-evals").expanduser())
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--keep-work", action="store_true")
    args = parser.parse_args(argv)
    out = args.out.expanduser().resolve()
    ev.need(not out.exists(), f"{out} exists; use a new directory")
    if args.suite != "public":
        ev.need(not ev.inside_repo(out), "private results must be written outside the repository")
    selected = cases(args.suite, args.case)
    if args.wheel:
        wheel = args.wheel.resolve()
    else:
        wheel, _ = ev.build_wheel(Path(tempfile.mkdtemp(prefix="srbl-llbc-diff-")), args.allow_dirty)
    seed = next((r for r in sorted(ev.repo_roots()) if (r / ".lake").is_dir()), None)
    library, library_info = ev.prime_library(args.cache.resolve(), seed)
    out.mkdir(parents=True)
    bindir = _make_venv(out / "_venv", wheel)
    scan_cache = out / "_scan_cache"
    scan_cache.mkdir(exist_ok=True)
    ctx = dict(out=out, wheel=wheel, library=library, bindir=bindir, scan_cache=scan_cache,
               keep_work=args.keep_work)

    def one(case):
        try:
            text = run_arm(case, "text", ctx)
            llbc = run_arm(case, "llbc", ctx)
        except (ev.EvalError, OSError, ValueError, subprocess.SubprocessError) as error:
            return case["id"], dict(error=f"{type(error).__name__}: {error}", endpoints={})
        r = dict(endpoints=compare(text, llbc), text_exit=text.get("exit_code"), llbc_exit=llbc.get("exit_code"))
        if llbc.get("stub"):
            r["llbc_note"] = "stub: " + llbc["stub"]
        if text.get("effects_error"):
            r["error"] = "effects dump failed: " + text["effects_error"][-300:]
        print(f"{case['id']}: {sum(1 for x in r['endpoints'].values() if x['lost'])} endpoints lost", flush=True)
        return case["id"], r

    with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
        results = dict(pool.map(one, selected))
    if not args.keep_work:
        shutil.rmtree(out / "_venv", ignore_errors=True)
        shutil.rmtree(scan_cache, ignore_errors=True)
    summary = summarize(results)
    summary.update(wheel_sha256=ev.digest(wheel.read_bytes()), library=library_info)
    ev.write(out / "report.json", dict(summary, results=results))
    ev.write(out / "summary.md", markdown(summary, results))
    print(markdown(summary, results))
    return summary["exit_code"]


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ev.EvalError, OSError, subprocess.CalledProcessError) as error:
        print(f"llbc diff setup failed: {error}", file=sys.stderr)
        sys.exit(2)
