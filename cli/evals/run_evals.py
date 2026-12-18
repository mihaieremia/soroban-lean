#!/usr/bin/env python3
"""Run srbl eval cases in isolation and compare verdicts with pinned expectations.

Each case runs the installed CLI from a freshly built wheel in a new virtual
environment, inside a new temporary directory, with offline Cargo, a cleared
environment and no earlier run, journal or chat context. Arms select the draft
provider: offline (no requests), claude or codex (bounded live requests).

    python3 cli/evals/run_evals.py --out /tmp/evals            # public, offline
    python3 cli/evals/run_evals.py --arm claude --arm codex --out /tmp/evals-live
    python3 cli/evals/run_evals.py --suite private --out ~/.srbl-private-evals/results/run1

Private cases live outside the repository in $SRBL_PRIVATE_EVALS (default
~/.srbl-private-evals/cases). Their results must also go outside it.

Outputs: summary.json, summary.md, junit.xml and per case receipt.json are
byte-stable for the offline arm. Wall-clock times and durations go only to
timing.json files. Absolute paths are replaced with placeholders.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import copy
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
import venv
from xml.etree import ElementTree as ET

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CASE_FORMAT = "srbl-eval-case-v1"
RECEIPT_FORMAT = "srbl-eval-receipt-v1"
SUMMARY_FORMAT = "srbl-eval-summary-v1"
ARMS = ("offline", "claude", "codex", "claude-intent", "codex-intent")
# Offline replay of an earlier live run's provider journal (srbl --replay-journal). Acceptance steps may
# name it; a case opts in through the live arm it replays.
JOURNAL_ARM = "journal"
STATUSES = ("open", "checked_under_model", "bridged_to_extraction", "refuted_under_model", "proved", "refuted",
            "conditional", "checked", "settled", "proved_guarded", "refuted_confirmed", "refuted_lean_only",
            "open_unverified", "ungrounded_shadow_blocked", "proved_composed", "refuted_untrusted_callee",
            "refuted_unchecked_try", "open_external_callee")
# An expected short status accepts its scoped forms.
STATUS_ALIASES = {
    "refuted": {"refuted", "refuted_under_model", "refuted_confirmed", "refuted_lean_only",
                "refuted_untrusted_callee", "refuted_unchecked_try"},
    "checked": {"checked_under_model", "bridged_to_extraction", "proved", "proved_guarded", "proved_composed"},
    "settled": {"refuted", "refuted_under_model", "refuted_confirmed", "refuted_lean_only",
                "refuted_untrusted_callee", "refuted_unchecked_try", "checked_under_model",
                "bridged_to_extraction", "proved", "proved_guarded", "proved_composed"},
}
ACCEPTANCE_FORMAT = "srbl-acceptance-v1"
HOST_ASSUMPTION = ("Production host correspondence is assumed, not checked: every verdict concerns the "
                   "extracted model of the pinned sources.")
SELECT_KEYS = {"id", "id_prefix", "group", "operation", "disposition", "status", "entrypoint", "entrypoints", "package",
               "reachability", "unchecked"}
RESERVED_ENV = {"PATH", "HOME", "TMPDIR", "SRBL_HOME", "CARGO_NET_OFFLINE", "CARGO_TARGET_DIR",
                "PYTHONPATH", "VIRTUAL_ENV", "AENEAS_HOME"}
CASE_KEYS = {"format", "id", "description", "tags", "manual", "source", "spec", "toolchain", "command", "arms", "timeout_seconds",
             "expect", "goal", "arm_expect", "arm_goal"}


class EvalError(Exception):
    """Setup or case-format failure. Never a verdict."""


def need(ok, message):
    if not ok:
        raise EvalError(message)


def digest(data):
    return sha256(data).hexdigest()


def canonical(obj):
    return json.dumps(obj, sort_keys=True, indent=2, ensure_ascii=False) + "\n"


def write(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(canonical(obj) if not isinstance(obj, str) else obj)


def private_root():
    return Path(os.environ.get("SRBL_PRIVATE_EVALS", "~/.srbl-private-evals")).expanduser()


def repo_roots():
    """The checkout and, for a worktree, the main checkout that contains it."""
    roots = {ROOT}
    try:
        common = subprocess.run(["git", "-C", ROOT, "rev-parse", "--path-format=absolute", "--git-common-dir"],
                                capture_output=True, text=True, check=True).stdout.strip()
        roots.add(Path(common).parent.resolve())
    except (OSError, subprocess.CalledProcessError):
        pass
    return roots


def inside_repo(path):
    path = path.resolve()
    return any(path == r or path.is_relative_to(r) for r in repo_roots())


# ---------------------------------------------------------------- cases

def load_case(path, suite):
    data = json.loads(path.read_text())
    need(isinstance(data, dict) and data.get("format") == CASE_FORMAT, f"{path.name}: expected {CASE_FORMAT}")
    need(set(data) <= CASE_KEYS, f"{path.name}: unknown keys {sorted(set(data) - CASE_KEYS)}")
    need(re.fullmatch(r"[a-z0-9][a-z0-9-]{0,63}", data.get("id", "")), f"{path.name}: invalid id")
    need(isinstance(data.get("command"), list) and data["command"] and
         all(isinstance(a, str) for a in data["command"]), f"{data['id']}: command must be a string list")
    need(not {"--workspace", "--out", "--soroban-lean", "--json", "--provider", "--mode", "--spec"} & set(data["command"]),
         f"{data['id']}: the runner supplies workspace, output, library, spec, mode and provider flags")
    if "spec" in data:
        limit = ROOT if suite == "public" else private_root().resolve()
        spec_path = (path.parent / data["spec"]).resolve()
        need(spec_path.is_file() and spec_path.is_relative_to(limit), f"{data['id']}: spec outside its suite")
        data["_spec"] = spec_path
    arms = data.setdefault("arms", list(ARMS))
    need(set(arms) <= set(ARMS), f"{data['id']}: unknown arm")
    env = data.get("toolchain", {}).get("env", {})
    need(not RESERVED_ENV & set(env), f"{data['id']}: toolchain env may not set {sorted(RESERVED_ENV & set(env))}")
    check_expect(data["id"], data.get("expect"), required=True)
    check_expect(data["id"], data.get("goal"))
    for key in ("arm_expect", "arm_goal"):
        for arm, extra in data.get(key, {}).items():
            need(arm in ARMS, f"{data['id']}: unknown arm in {key}")
            check_expect(data["id"], extra)
    source = data.get("source", {})
    need(source.get("kind") in ("path", "git"), f"{data['id']}: source kind must be path or git")
    if source["kind"] == "git":
        need(re.fullmatch(r"[0-9a-f]{40}", source.get("commit", "")), f"{data['id']}: pin a full commit")
    need(data.get("manual", False) in (True, False), f"{data['id']}: manual must be a boolean")
    need(isinstance(data.get("tags", []), list) and all(isinstance(x, str) for x in data.get("tags", [])),
         f"{data['id']}: tags must be strings")
    data["_file"] = path
    data["_suite"] = suite
    data["_sha256"] = digest(path.read_bytes())
    return data


SDK_KEYS = {"sdk", "host", "semantics", "toolchain", "toolchain_applied", "target"}
SDK_SEMANTICS = {"modeled", "substituted", "unsupported"}


def check_expect(case_id, expect, required=False):
    if expect is None:
        need(not required, f"{case_id}: expect is required")
        return
    need(isinstance(expect, dict) and set(expect) <= {"exit_code", "status", "obligations", "exhaustive", "translation", "sdk"},
         f"{case_id}: invalid expectation block")
    for package, want in expect.get("sdk", {}).items():
        need(isinstance(want, dict) and set(want) <= SDK_KEYS and want.get("semantics") in SDK_SEMANTICS,
             f"{case_id}: invalid sdk expectation for {package}")
    for row in expect.get("obligations", []):
        need(set(row) <= {"select", "status", "reason", "witness", "predicate", "note", "count"} and
             isinstance(row.get("select"), dict) and set(row["select"]) <= SELECT_KEYS
             and row.get("status") in STATUSES and
             (set(row.get("count", {})) <= {"min"} and all(type(v) is int and v > 0 for v in row.get("count", {}).values())),
             f"{case_id}: invalid obligation expectation {row}")
    for status, bound in expect.get("translation", {}).items():
        need(isinstance(status, str) and isinstance(bound, dict) and set(bound) <= {"min", "max"}
             and all(type(v) is int and v >= 0 for v in bound.values()), f"{case_id}: invalid translation bound")


def _peek(path):
    """The id, tags and manual flag of a case file, without validating it."""
    try:
        data = json.loads(path.read_text())
    except (OSError, ValueError) as error:
        return dict(id=None, tags=[], manual=False, error=str(error))
    if not isinstance(data, dict):
        return dict(id=None, tags=[], manual=False, error="not a JSON object")
    tags = data.get("tags", [])
    return dict(id=data.get("id"), tags=tags if isinstance(tags, list) else [], manual=data.get("manual") is True)


def discover(suite, wanted, include_manual=False, tags=None):
    """Cases of a suite, validating only the selected ones.

    Selection is by id (`wanted`), by tag (`tags`, for acceptance runs, which
    include manual cases) or by default every non-manual case. A `manual` case
    (a long corpus scan) runs only when named or tagged. An unselected case
    that fails validation is reported in one warning line and does not stop
    the run.
    """
    if suite == "public":
        folder = HERE / "cases"
    else:
        folder = private_root() / "cases"
        need(not inside_repo(folder), "private cases must live outside the repository")
    need(folder.is_dir(), f"no case directory at {folder}")
    files = sorted([*folder.glob("*.json"), *folder.glob("*/case.json")])
    peeks = [(path, _peek(path)) for path in files]
    ids = [peek["id"] for _, peek in peeks if peek["id"] is not None]
    need(len(ids) == len(set(ids)), "duplicate case id")
    if wanted:
        missing = set(wanted) - set(ids)
        need(not missing, f"unknown case: {sorted(missing)}")

    def selected(peek):
        if wanted:
            return peek["id"] in wanted
        if tags is not None:
            return bool(set(tags) & set(peek["tags"]))
        return include_manual or not peek["manual"]
    cases, skipped = [], []
    for path, peek in peeks:
        if selected(peek):
            cases.append(load_case(path, suite))
            continue
        try:
            load_case(path, suite)
        except (EvalError, KeyError, TypeError, ValueError) as error:
            skipped.append(f"{peek['id'] or path.name}: {error}")
    if skipped:
        print(f"warning: unselected {suite} cases fail validation and were skipped: " + "; ".join(skipped),
              file=sys.stderr)
    if tags is None:
        need(cases, "no cases selected")
    return cases


def materialize(case, dest):
    """Copy pinned source into dest, apply files and patches, return an input listing."""
    source = case["source"]
    base = case["_file"].parent
    if source["kind"] == "path":
        origin = (base / source["path"]).resolve()
        limit = ROOT if case["_suite"] == "public" else private_root().resolve()
        need(origin.is_dir() and origin.is_relative_to(limit), f"{case['id']}: source path outside its suite")
        shutil.copytree(origin, dest, ignore=shutil.ignore_patterns("target", ".git", ".srbl"), symlinks=True)
    else:
        repo = Path(source["repo"]).expanduser()
        if not repo.is_absolute():
            repo = (base / repo).resolve()
        commit = subprocess.run(["git", "-C", repo, "rev-parse", "--verify", source["commit"] + "^{commit}"],
                                capture_output=True, text=True)
        need(commit.returncode == 0 and commit.stdout.strip() == source["commit"],
             f"{case['id']}: pinned commit unavailable")
        dest.mkdir(parents=True)
        tree = source["commit"] + (":" + source["subdir"] if source.get("subdir") else "")
        archive = subprocess.run(["git", "-C", repo, "archive", "--format=tar", tree],
                                 capture_output=True, check=True).stdout
        subprocess.run(["tar", "-xf", "-", "-C", dest], input=archive, check=True)
    for item in source.get("files", []):
        target = dest / item["dest"]
        need(target.resolve().is_relative_to(dest.resolve()), f"{case['id']}: file outside workspace")
        if "from_repo" in item:
            text = (ROOT / item["from_repo"]).read_text()
        else:
            origin = (base / item["from"]).resolve()
            need(origin.is_file(), f"{case['id']}: missing file {item['from']}")
            text = origin.read_text()
        for old, new in item.get("replace", []):
            need(old in text, f"{case['id']}: replacement {old!r} not found")
            text = text.replace(old, new)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text)
    for patch in source.get("patches", []):
        target = dest / patch["file"]
        text = target.read_text()
        need(text.count(patch["old"]) == 1, f"{case['id']}: patch text must occur exactly once in {patch['file']}")
        target.write_text(text.replace(patch["old"], patch["new"]))
    for path in dest.rglob("*"):
        need(not path.is_symlink(), f"{case['id']}: symlinks are not allowed in eval sources")
    files = {str(p.relative_to(dest)): digest(p.read_bytes()) for p in sorted(dest.rglob("*")) if p.is_file()}
    return dict(sha256=digest(canonical(files).encode()), files=files)


# ---------------------------------------------------------------- environment

def git(*args, cwd=ROOT):
    return subprocess.run(["git", "-C", cwd, *args], capture_output=True, text=True, check=True).stdout.strip()


def _wheel_skip(name):
    parts = Path(name).parts
    if not parts:
        return True
    if any(p in {".srbl", ".lake", "target", "__pycache__", ".pytest_cache"} or p.endswith(".egg-info") for p in parts):
        return True
    if len(parts) >= 2 and parts[0] == "cli" and parts[1] in {"build", "dist"}:
        return True
    return False


def build_wheel(dest, allow_dirty):
    """Build the wheel from committed files, or from tracked and untracked working files when allowed."""
    head = git("rev-parse", "HEAD")
    dirty = bool(git("status", "--porcelain"))
    need(not dirty or allow_dirty, "uncommitted changes: commit them, pass --wheel, or pass --allow-dirty")
    with tempfile.TemporaryDirectory(prefix="srbl-eval-wheel-") as tmp:
        tree = Path(tmp) / "src"
        tree.mkdir()
        if dirty:
            for name in git("ls-files", "-z", "-c", "-o", "--exclude-standard").split("\0"):
                if name and not _wheel_skip(name) and (ROOT / name).is_file():
                    (tree / name).parent.mkdir(parents=True, exist_ok=True)
                    shutil.copy2(ROOT / name, tree / name)
        else:
            archive = subprocess.run(["git", "-C", ROOT, "archive", "--format=tar", head],
                                     capture_output=True, check=True).stdout
            subprocess.run(["tar", "-xf", "-", "-C", tree], input=archive, check=True)
        env = dict(os.environ, SOURCE_DATE_EPOCH=git("log", "-1", "--format=%ct"), PYTHONDONTWRITEBYTECODE="1")
        env.pop("PYTHONPATH", None)
        subprocess.run([sys.executable, "-m", "pip", "wheel", "--no-deps", "--quiet",
                        tree / "cli", "--wheel-dir", Path(tmp) / "wheels"], check=True, env=env,
                       stdout=subprocess.DEVNULL)
        wheel, = (Path(tmp) / "wheels").glob("srbl-*.whl")
        dest.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(wheel, dest / wheel.name)
    return dest / wheel.name, dict(commit=head, dirty=dirty)


LEAN_PATHS = ("SorobanLean", "SorobanLean.lean", "aeneas-bridge", "lakefile.toml", "lake-manifest.json",
              "lean-toolchain")


def _lean_working_files():
    files = []
    for name in git("ls-files", "-z", "-c", "-o", "--exclude-standard", "--", *LEAN_PATHS).split("\0"):
        if not name or _wheel_skip(name):
            continue
        base = Path(name).name
        if base.startswith("tmp") and base.endswith(".lean"):
            continue
        if (ROOT / name).is_file():
            files.append(name)
    return sorted(set(files))


def prime_library(cache, seed, allow_dirty=False):
    """A primed soroban-lean checkout per commit (or working tree when allow_dirty), shared read-only across cases."""
    head = git("rev-parse", "HEAD")
    dirty_lean = bool(git("status", "--porcelain", "--", *LEAN_PATHS)) if allow_dirty else False
    if allow_dirty:
        lean_files = _lean_working_files()
        manifest = "\n".join(f"{name}\0{digest((ROOT / name).read_bytes())}" for name in lean_files)
        key = digest(manifest.encode())[:20]
    else:
        lean_files = None
        key = digest(git("ls-tree", "-r", "HEAD", "--", *LEAN_PATHS).encode())[:20]
    target = cache / "lean" / key
    if not ((target / ".primed").is_file() and (target / "examples/fee-split/lean/lake-manifest.json").is_file()):
        cache.mkdir(parents=True, exist_ok=True)
        work = Path(tempfile.mkdtemp(prefix="prime-", dir=cache))
        archive = subprocess.run(["git", "-C", ROOT, "archive", "--format=tar", head], capture_output=True,
                                 check=True).stdout
        subprocess.run(["tar", "-xf", "-", "-C", work], input=archive, check=True)
        if allow_dirty:
            for deleted in git("ls-files", "-z", "--deleted", "--", *LEAN_PATHS).split("\0"):
                if deleted:
                    (work / deleted).unlink(missing_ok=True)
            for name in lean_files:
                (work / name).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(ROOT / name, work / name)
        if seed and (seed / ".lake").is_dir():
            shutil.copytree(seed / ".lake", work / ".lake", symlinks=True)
        proc = subprocess.run(["lake", "build"], cwd=work, capture_output=True, text=True)
        need(proc.returncode == 0, "lake build failed in the primed library:\n" + proc.stdout[-2000:])
        (work / ".primed").write_text((f"{head}-dirty" if dirty_lean else head) + "\n")
        target.parent.mkdir(parents=True, exist_ok=True)
        if target.exists():
            shutil.rmtree(target)
        work.rename(target)
    prime_bridge(target, seed)
    return target, dict(lean_tree_sha256=key, primed_from_commit=(target / ".primed").read_text().strip())


# Custody claims, draft bridges, fixed-point specs, and cross-contract proofs import these modules.
BRIDGE_MODULES = (
    "SorobanLeanAeneas.Custody",
    "SorobanLeanAeneas.DraftBridge",
    "SorobanLeanAeneas.FixedPointMathSpecs",
    "SorobanLeanAeneas.CrossContract",
)


def prime_bridge(library, seed):
    """Build the bridge modules that custody claims and draft bridges import, once per primed library."""
    bridge = library / "aeneas-bridge"
    if not bridge.is_dir() or (library / ".primed-bridge").is_file():
        return
    seeded = seed / "aeneas-bridge" / ".lake" if seed else None
    if seeded and seeded.is_dir() and not (bridge / ".lake").exists():
        shutil.copytree(seeded, bridge / ".lake", symlinks=True)
    proc = subprocess.run(["lake", "build", *BRIDGE_MODULES], cwd=bridge, capture_output=True, text=True)
    oleans = [bridge / ".lake/build/lib/lean" / (m.replace(".", "/") + ".olean") for m in BRIDGE_MODULES]
    need(proc.returncode == 0 and all(o.is_file() for o in oleans),
         "lake build of the bridge modules failed in the primed library:\n" + proc.stdout[-2000:])
    (library / ".primed-bridge").write_text("\n".join(BRIDGE_MODULES) + "\n")


def provider_of(arm):
    return arm.split("-")[0]


def tool_path(arm):
    names = ["cargo", "rustc", "rustup", "lake", "lean", "elan", "stellar", "git", "tar", "patch", "cc"]
    names += {"claude": ["claude"], "codex": ["codex", "node"]}.get(provider_of(arm), [])
    dirs = []
    for name in names:
        found = shutil.which(name)
        if found and str(Path(found).parent) not in dirs:
            dirs.append(str(Path(found).parent))
    return dirs + [d for d in ("/usr/local/bin", "/usr/bin", "/bin") if d not in dirs]


def case_env(case, arm, work, library, bindir):
    env = {"PATH": ":".join([str(bindir), *tool_path(arm)]), "HOME": os.environ["HOME"],
           "LANG": "C.UTF-8", "TMPDIR": str(work / "tmp"), "CARGO_NET_OFFLINE": "true",
           "GIT_ALLOW_PROTOCOL": "file", "MATHLIB_NO_CACHE_ON_UPDATE": "1", "SRBL_HOME": str(library),
           "PYTHONDONTWRITEBYTECODE": "1", "CARGO_TERM_COLOR": "never", "NO_COLOR": "1",
           # An empty wrapper overrides a user-configured compiler cache: a cache daemon
           # outlives the case that started it, together with that case's deleted TMPDIR.
           "RUSTC_WRAPPER": ""}
    for key in ("USER", "AENEAS_HOME", "RUSTUP_HOME", "CARGO_HOME", "ELAN_HOME", "CODEX_HOME"):
        if key in os.environ:
            env[key] = os.environ[key]
    env.update(case.get("toolchain", {}).get("env", {}))
    return env


def versions(env, cwd, arm, bindir):
    def probe(*cmd):
        try:
            p = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=60)
            return (p.stdout or p.stderr).strip().splitlines()[0] if p.returncode == 0 else f"exit {p.returncode}"
        except (OSError, IndexError, subprocess.TimeoutExpired):
            return "unavailable"
    found = dict(srbl=probe(bindir / "srbl", "--version"), python=probe(bindir / "python", "--version"),
                 rustc=probe("rustc", "--version"), cargo=probe("cargo", "--version"), git=probe("git", "--version"))
    try:
        doctor = json.loads(subprocess.run([bindir / "srbl", "doctor", "--json"], cwd=cwd, env=env,
                                           capture_output=True, text=True, timeout=120).stdout)
        for tool, row in doctor.items():
            found[tool] = row.get("version", "unavailable").splitlines()[0] if row.get("ok") else "unavailable"
    except (OSError, ValueError, AttributeError, subprocess.TimeoutExpired):
        found["doctor"] = "unavailable"
    if arm != "offline":
        found[provider_of(arm)] = probe(provider_of(arm), "--version")
    return found


# ---------------------------------------------------------------- verdicts

TRANSLATION_CATEGORIES = ("translated_natively", "codec_conditional", "adapter_required")


def translation_category(entry):
    """Native translation, translation conditional on a codec or boundary adapter, or the raw status."""
    if any((entry.get(f) or {}).get("status") == "conditional" for f in ("codec_translation", "boundary_translation")):
        return "codec_conditional"
    status = entry.get("translation", "unknown")
    return "translated_natively" if status == "translated" else status


def translation_counts(endpoint_index):
    counts = Counter(translation_category(v) for v in endpoint_index.values())
    return {k: counts.get(k, 0) for k in TRANSLATION_CATEGORIES} | dict(sorted(
        (k, v) for k, v in counts.items() if k not in TRANSLATION_CATEGORIES))


def rows_from(result, repository):
    """One row per requirement or advisory record, joined with its inference."""
    inferences = {r["id"]: r for r in (result.get("repository") or {}).get("inferences", [])}
    obligations = {r["id"]: r for r in result.get("obligations", [])}
    rows = []
    for group in ("requirements", "advisory"):
        for rec in repository.get(group, []):
            source = inferences.get(rec["id"]) or obligations.get(rec["id"]) or {}
            predicate = source.get("predicate") or {}
            row = dict(id=rec["id"], group=group.rstrip("s"),
                       operation=predicate.get("operation"), status=rec["status"],
                       disposition=rec.get("disposition"), entrypoints=rec.get("entrypoints", []),
                       diagnostics=rec.get("diagnostics", []))
            review = [d.split(": ", 1)[1] for d in row["diagnostics"] if d.startswith("Source review: ")]
            if review:
                row["review"] = review[0]
            reach = source.get("reachability") or rec.get("reachability")
            if reach:
                row["reachability"] = reach
            row.update(catch_evidence(source, rec))
            if not row.get("reachability"):
                wr = row.get("witness_replay")
                if (
                    (isinstance(wr, dict) and wr.get("status") == "confirmed")
                    or source.get("replay") == "confirmed"
                    or rec.get("replay") == "confirmed"
                ):
                    row["reachability"] = "replayed"
            if "unchecked_counterexample" in source:
                row["unchecked"] = True
            if "counterexample" in source:
                row["counterexample"] = source["counterexample"]
            if predicate:
                row["predicate"] = predicate
            if "sdk_semantics" in rec:
                row["sdk_semantics"] = rec["sdk_semantics"]
                row["sdk_assumptions"] = sorted(a for a in rec.get("assumptions", [])
                                                if "semantics not modeled" in a or "is unsupported" in a)
            rows.append(row)
    arg_val = repository.get("arg_validation")
    if arg_val is None:
        arg_val = (result.get("repository") or {}).get("arg_validation")
    for av_row in arg_val or []:
        row = dict(
            id=av_row["id"],
            group=av_row.get("group", "requirement"),
            operation=av_row.get("kind", "argument_validation"),
            status=av_row.get("status", "open_unverified"),
            disposition=av_row.get("finding_class"),
            entrypoints=av_row.get("entrypoints", []),
            diagnostics=av_row.get("missing_checks", []),
        )
        if av_row.get("witness_args") is not None:
            row["counterexample"] = {"arguments": av_row["witness_args"]}
        if isinstance(av_row.get("witness_replay"), dict):
            row["witness_replay"] = av_row["witness_replay"]
            if av_row["witness_replay"].get("status") == "confirmed":
                row["reachability"] = "replayed"
        if "sdk_semantics" in av_row:
            row["sdk_semantics"] = av_row["sdk_semantics"]
            row["sdk_assumptions"] = sorted(a for a in av_row.get("assumptions", [])
                                            if "semantics not modeled" in a or "is unsupported" in a)
        rows.append(row)
    cc_graph = repository.get("cross_contract")
    if cc_graph is None:
        cc_graph = (result.get("repository") or {}).get("cross_contract")
    if isinstance(cc_graph, dict):
        for edge in cc_graph.get("verified_edges") or []:
            ep = f"{edge.get('caller_pkg', '?')}::{edge.get('caller_ep', '?')}"
            row = dict(
                id=edge["edge_id"],
                group="advisory",
                operation="cross_contract",
                status=edge.get("status", "open_unverified"),
                disposition=edge.get("callee_kind"),
                entrypoints=[ep],
                diagnostics=[],
            )
            if isinstance(edge.get("witness_replay"), dict):
                row["witness_replay"] = edge["witness_replay"]
                if edge["witness_replay"].get("status") == "confirmed":
                    row["reachability"] = "replayed"
            if "sdk_semantics" in edge:
                row["sdk_semantics"] = edge["sdk_semantics"]
                row["sdk_assumptions"] = sorted(a for a in edge.get("assumptions", [])
                                                if "semantics not modeled" in a or "is unsupported" in a)
            rows.append(row)
    return rows


def sdk_failures(expected, packages, rows):
    """Compare the per-package SDK disposition and require it on every affected row."""
    failures = []
    for package, want in expected.items():
        got = packages.get(package)
        if got is None:
            failures.append(f"sdk {package}: no detected SDK disposition")
            continue
        for key, value in want.items():
            if got.get(key) != value:
                failures.append(f"sdk {package}: {key} {got.get(key)!r}, expected {value!r}")
        if got.get("semantics") == "modeled":
            continue
        for row in rows:
            if not any(t.split("::")[0] == package for t in row.get("entrypoints", [])):
                continue
            tagged = [x for x in row.get("sdk_semantics", []) if x.get("package") == package]
            if not tagged or tagged[0].get("semantics") != got["semantics"]:
                failures.append(f"sdk {package}: row {row['id']} lacks the {got['semantics']} disposition")
            if got.get("assumption") not in row.get("sdk_assumptions", []):
                failures.append(f"sdk {package}: row {row['id']} lacks the SDK assumption")
    return failures


_REPLAY_KEYS = ("status", "reachability", "observed", "input_sha256", "source_sha256", "lock_sha256",
                "replay_lock_sha256", "refined")
_REFINEMENT_KEYS = ("first_response_sha256", "failure", "revised_response_sha256", "revised_status")


def catch_evidence(source, record):
    """What a receipt needs to explain a verdict on its own, deterministically.

    Provider stage and response digests, the Lean report digest, the native replay
    (its reason only when it did not merely fail to build), the substituted witness
    and every assumption, including the stated host correspondence.
    """
    out = {}
    for key in ("source", "intent", "correspondence", "model_report", "receipt", "theorem_types",
                "witness_substitution", "provenance", "resolution"):
        value = source.get(key, record.get(key))
        if value not in (None, {}, []):
            out[key] = value
    assumptions = source.get("assumptions") or record.get("assumptions")
    if assumptions:
        out["assumptions"] = list(assumptions)
    replay = source.get("witness_replay")
    if not isinstance(replay, dict):
        replay = record.get("witness_replay")
    if isinstance(replay, dict):
        evidence = {k: replay[k] for k in _REPLAY_KEYS if k in replay}
        if replay.get("status") == "not_reached":
            evidence["reason"] = replay.get("reason")
        setup = replay.get("setup")
        if isinstance(setup, dict):
            evidence["setup"] = {k: setup[k] for k in ("stage", "status", "provider", "packet_sha256",
                                                      "response_sha256", "refined") if k in setup}
        refinement = replay.get("refinement")
        if isinstance(refinement, dict):
            evidence["refinement"] = {k: refinement[k] for k in _REFINEMENT_KEYS if k in refinement}
        out["witness_replay"] = evidence
    if "unchecked_counterexample" in source:
        out["unchecked_counterexample"] = source["unchecked_counterexample"]
    return out


_CAUGHT_STATUSES = (
    "refuted",
    "refuted_under_model",
    "refuted_confirmed",
    "refuted_unchecked_try",
    "refuted_untrusted_callee",
)


def _caught(row):
    return row["status"] in _CAUGHT_STATUSES or row.get("unchecked")


def catch_markdown(receipts):
    """How each refutation was reached, from the receipts alone."""
    lines = ["# How it was caught", ""]
    found = False
    for r in sorted(receipts, key=lambda r: (r["case"], r["arm"])):
        rows = sorted((row for row in r["rows"] if _caught(row)),
                      key=lambda row: (row["status"] not in _CAUGHT_STATUSES, row["id"]))
        if not rows:
            continue
        found = True
        goal = "-" if r["goal"] is None else "met" if r["goal"]["met"] else "unmet"
        lines += [f"## {r['case']} ({r['arm']}, goal {goal})", ""]
        provider = r.get("provider") or {}
        if provider.get("provider"):
            lines.append(f"Provider `{provider['provider']}`"
                         + (f" model `{provider['model']}`" if provider.get("model") else "")
                         + f", {provider.get('requests', 0)} requests"
                         + (f", journal replayed `{r['replayed_journal_sha256'][:16]}`"
                            if r.get("replayed_journal_sha256") else "") + ".")
            lines.append("")
        for row in rows:
            lines += _catch_row(row)
    if not found:
        lines.append("No refutation in these receipts.")
    return "\n".join(lines) + "\n"


def _catch_row(row):
    predicate = row.get("predicate") or {}
    lines = [f"### `{row['id']}` on {', '.join(f'`{e}`' for e in row['entrypoints'])}", "",
             f"- Status: **{row['status']}**" + (f", reachability **{row['reachability']}**"
                                                  if row.get("reachability") else ""),
             ("- Proposed by: srbl inference from the extracted effects (deterministic, no provider)"
              if row.get("source") == "inferred" else
              f"- Proposed by: {row.get('source', '?')} (intent {row.get('intent', '?')})")
             + (f", provider {row['provenance'].get('provider')} stage {row['provenance'].get('stage')} "
                f"response `{str(row['provenance'].get('response_sha256'))[:16]}`"
                if isinstance(row.get("provenance"), dict) else "")]
    if predicate:
        observed = "; ".join(f"{o.get('key')} {'+' if o.get('sign', 1) > 0 else '-'}{o.get('amount')}"
                             for o in predicate.get("observations", []))
        lines.append(f"- Draft: `{predicate.get('operation')}`" + (f" ({observed})" if observed else ""))
    witness = row.get("counterexample") or row.get("unchecked_counterexample")
    if witness:
        lines.append(f"- Lean refutation: report `{row.get('model_report', '-')}`, receipt "
                     f"`{str(row.get('receipt', '-'))[:16]}`; witness arguments `{json.dumps(witness.get('arguments'), sort_keys=True)}`, "
                     f"aliases `{json.dumps(witness.get('aliases'))}`, key {witness.get('key')}, "
                     f"pre `{json.dumps(witness.get('pre'), sort_keys=True)}`, post `{json.dumps(witness.get('post'))}`"
                     + (f", unless `{json.dumps(witness['unless'], sort_keys=True)}`" if witness.get("unless") else ""))
    if row.get("witness_substitution"):
        sub = row["witness_substitution"]
        lines.append(f"- Witness values drafted at stage `{sub.get('source')}` for {', '.join(sub.get('arguments') or [])}"
                     + (" and the tracked pre value" if sub.get("tracked") else "")
                     + "; rechecked in the model and in Lean on these exact values.")
    replay = row.get("witness_replay")
    if replay:
        setup = replay.get("setup") or {}
        text = f"- Native replay: **{replay.get('status')}**"
        if replay.get("observed"):
            text += (f", observed post `{replay['observed'].get('post_state')}`, "
                     f"return `{replay['observed'].get('return_value')}`")
        if replay.get("reason"):
            text += f", reason: {replay['reason']}"
        if setup:
            text += (f"; setup {setup.get('status')} by {setup.get('provider', '-')} at `{setup.get('stage')}`, "
                     f"response `{str(setup.get('response_sha256', '-'))[:16]}`")
        lines.append(text)
        refinement = replay.get("refinement")
        if isinstance(refinement, dict):
            first_sha = str(refinement.get("first_response_sha256") or "-")[:16]
            rev_sha = str(refinement.get("revised_response_sha256") or "-")[:16]
            rev_status = refinement.get("revised_status") or "-"
            failure = refinement.get("failure") or "-"
            lines.append(f"- Setup refinement: first response `{first_sha}` failed (`{failure}`), "
                         f"revised setup {rev_status} response `{rev_sha}`.")
    lines.append(f"- Host correspondence: **{row.get('correspondence', 'not stated')}**"
                 " (a refutation under the model is evidence about the extracted model; host faithfulness "
                 "is an assumption unless this says proved).")
    for assumption in row.get("assumptions", []):
        lines.append(f"  - Assumption: {assumption}")
    return lines + [""]


def resolve(obj, path):
    for part in re.findall(r"[^.\[\]]+", path):
        if isinstance(obj, list):
            need(part.isdigit() and int(part) < len(obj), f"no index {part} in {path}")
            obj = obj[int(part)]
        else:
            need(isinstance(obj, dict) and part in obj, f"no field {part} in {path}")
            obj = obj[part]
    return obj


def constraint_failures(target, constraints, label):
    failures = []
    if target is None:
        return [f"{label} missing"] if constraints else []
    for item in constraints:
        try:
            if "eq" in item:
                a, b = item["eq"]
                ok = resolve(target, a) == resolve(target, b)
            elif "ne" in item:
                a, b = item["ne"]
                ok = resolve(target, a) != resolve(target, b)
            elif "equals" in item:
                path, value = item["equals"]
                ok = resolve(target, path) == value
            else:
                raise EvalError(f"unknown constraint {item}")
        except EvalError as error:
            failures.append(f"{label}: {error}")
            continue
        if not ok:
            failures.append(f"{label} constraint failed: {json.dumps(item, sort_keys=True)}")
    return failures


def matches(row, select):
    for key, value in select.items():
        if key == "id_prefix":
            if not row["id"].startswith(value):
                return False
        elif key == "entrypoint":
            if value not in row["entrypoints"]:
                return False
        elif key == "package":
            if not any(e.startswith(value + "::") for e in row["entrypoints"]):
                return False
        elif key == "entrypoints":
            if sorted(value if isinstance(value, list) else [value]) != sorted(row["entrypoints"]):
                return False
        elif key == "status":
            if row["status"] not in STATUS_ALIASES.get(value, {value}):
                return False
        elif row.get(key) != value:
            return False
    return True


def arm_expectation(case, arm, base="expect", overrides="arm_expect"):
    """Arm overrides replace top-level keys, and replace or add obligations by selector."""
    if case.get(base) is None:
        return None
    expect = copy.deepcopy(case[base])
    for key, value in case.get(overrides, {}).get(arm, {}).items():
        if key != "obligations":
            expect[key] = value
            continue
        rows = expect.setdefault("obligations", [])
        for want in value:
            same = [i for i, w in enumerate(rows) if w["select"] == want["select"]]
            if same:
                rows[same[0]] = want
            else:
                rows.append(want)
    return expect


def evaluate(expect, outcome, *, exhaustive_default=True):
    """Return (failures, matched ids). An absent block evaluates to no failures."""
    failures, used = [], set()
    if expect is None:
        return failures, used
    if "exit_code" in expect and outcome["exit_code"] != expect["exit_code"]:
        failures.append(f"exit code {outcome['exit_code']}, expected {expect['exit_code']}")
    if "status" in expect and outcome.get("status") != expect["status"]:
        failures.append(f"run status {outcome.get('status')}, expected {expect['status']}")
    rows = outcome.get("rows", [])
    counts = outcome.get("translation") or {}
    for status, bound in expect.get("translation", {}).items():
        have = counts.get(status, 0)
        if have < bound.get("min", 0) or have > bound.get("max", have):
            failures.append(f"translation {status}: {have}, expected {bound}")
    for want in expect.get("obligations", []):
        hits = [r for r in rows if matches(r, want["select"])]
        label = json.dumps(want["select"], sort_keys=True)
        if "count" in want:
            # At least `min` matching rows must reach the status and satisfy constraints; others may stay open.
            good = [
                r for r in hits
                if r["status"] in STATUS_ALIASES.get(want["status"], {want["status"]})
                and not constraint_failures(r.get("counterexample"), want.get("witness", []), label + " witness")
                and not constraint_failures(r.get("predicate"), want.get("predicate", []), label + " predicate")
            ]
            used.update(r["id"] for r in hits)
            if len(good) < want["count"]["min"]:
                failures.append(f"{label}: {len(good)} of {len(hits)} rows {want['status']}, "
                                f"expected at least {want['count']['min']}")
            continue
        if len(hits) != 1:
            failures.append(f"{label}: matched {len(hits)} rows, expected exactly one")
            continue
        row, = hits
        used.add(row["id"])
        if row["status"] not in STATUS_ALIASES.get(want["status"], {want["status"]}):
            failures.append(f"{label}: status {row['status']}, expected {want['status']}")
        reason = want.get("reason", {})
        allowed = reason.get("disposition")
        if isinstance(allowed, str):
            allowed = [allowed]
        if allowed is not None and row.get("disposition") not in allowed:
            failures.append(f"{label}: disposition {row.get('disposition')}, expected {reason['disposition']}")
        if "diagnostic" in reason and not any(reason["diagnostic"] in d for d in row["diagnostics"]):
            failures.append(f"{label}: no diagnostic containing {reason['diagnostic']!r}")
        failures += constraint_failures(row.get("counterexample"), want.get("witness", []), label + " witness")
        failures += constraint_failures(row.get("predicate"), want.get("predicate", []), label + " predicate")
    if "sdk" in expect:
        failures += sdk_failures(expect["sdk"], outcome.get("sdk", {}), rows)
    if expect.get("exhaustive", False) and exhaustive_default and expect.get("obligations"):
        checks_extended = any(
            any(k in w["select"] and str(w["select"][k]).startswith(("argval:", "xcall:", "argument_validation", "cross_contract"))
                for k in ("id", "id_prefix", "operation"))
            for w in expect.get("obligations", [])
        )
        extra = sorted(
            r["id"] for r in rows
            if r["id"] not in used and (checks_extended or not r["id"].startswith(("argval:", "xcall:")))
        )
        if extra:
            failures.append(f"unexpected rows: {extra}")
    return failures, used


# ---------------------------------------------------------------- one case

class Normalizer:
    def __init__(self, mapping):
        self.pairs = sorted(((str(k), v) for k, v in mapping.items() if k), key=lambda kv: -len(kv[0]))

    def __call__(self, obj):
        if isinstance(obj, str):
            for raw, token in self.pairs:
                obj = obj.replace(raw, token)
            return obj
        if isinstance(obj, list):
            return [self(v) for v in obj]
        if isinstance(obj, dict):
            return {self(k): self(v) for k, v in obj.items()}
        return obj


def arm_flags(arm, args, root):
    if arm == JOURNAL_ARM:
        return ["--mode", "offline", "--provider", "offline", "--replay-journal", str(root.parent / "journal.json")]
    if arm == "offline":
        return ["--mode", "offline", "--provider", "offline"]
    provider = provider_of(arm)
    flags = ["--mode", "hybrid", "--provider", provider, "--synthetic-root", str(root),
             "--max-requests", str(args.max_requests), "--budget", str(args.provider_budget),
             "--timeout", str(args.provider_timeout)]
    if provider == "claude":
        flags += ["--provider-max-usd", str(args.provider_max_usd)]
    if arm.endswith("-intent"):
        flags.append("--draft-intent")
    flags += ["--skills", args.provider_skills]
    if provider == "codex":
        flags += ["--provider-model", args.codex_model] if args.codex_model else []
        flags += [a for c in args.codex_config for a in ("--provider-config", c)]
    return flags


def run_case(case, arm, args, ctx, rep=1):
    dest = ctx["out"] / arm / (case["id"] if rep == 1 else f"{case['id']}~{rep}")
    dest.mkdir(parents=True)
    timing = dict(started_at=datetime.now(timezone.utc).isoformat(timespec="seconds"), phases={})
    work = Path(tempfile.mkdtemp(prefix="srbl-eval-"))
    root = work / "root"
    workspace = root / "ws"
    norm = Normalizer({work: "<work>", ctx["library"]: "<soroban-lean>", ctx["out"]: "<out>",
                       os.environ["HOME"]: "<home>"})
    receipt = dict(format=RECEIPT_FORMAT, case=case["id"], case_sha256=case["_sha256"], suite=case["_suite"],
                   arm=arm, wheel_sha256=ctx["wheel_sha256"], library=ctx["library_info"])
    outcome = dict(exit_code=None, status=None, rows=[])
    try:
        clock = time.monotonic()
        (work / "tmp").mkdir()
        root.mkdir()
        receipt["inputs"] = materialize(case, workspace)
        if arm == JOURNAL_ARM:
            need(args.replay_from is not None and args.replay_from.is_dir(),
                 "the journal arm needs --replay-from with an earlier output directory")
            transcript = args.replay_from.resolve() / args.replay_arm / case["id"] / "provider-transcript.json"
            need(transcript.is_file(), f"no recorded {args.replay_arm} journal for {case['id']}")
            shutil.copyfile(transcript, work / "journal.json")
            receipt["replayed_journal_sha256"] = digest(transcript.read_bytes())
        spec_args = []
        if "_spec" in case:
            shutil.copyfile(case["_spec"], root / "spec.json")
            receipt["inputs"]["spec_sha256"] = digest((root / "spec.json").read_bytes())
            spec_args = ["--spec", str(root / "spec.json")]
        venv_dir = work / "venv"
        venv.create(venv_dir, with_pip=True, symlinks=True)
        bindir = venv_dir / "bin"
        subprocess.run([bindir / "python", "-I", "-m", "pip", "--isolated", "install", "--no-index", "--no-deps",
                        "--quiet", ctx["wheel"]], check=True, capture_output=True)
        env = case_env(case, arm, work, ctx["library"], bindir)
        receipt["env"] = norm({k: env[k] for k in sorted(env) if k not in ("TMPDIR", "USER")})
        receipt["tools"] = norm(versions(env, ctx["library"], arm, bindir))
        for tool, prefix in case.get("toolchain", {}).get("require", {}).items():
            need(str(receipt["tools"].get(tool, "")).startswith(prefix),
                 f"{tool} is {receipt['tools'].get(tool)}, case requires {prefix}")
        timing["phases"]["setup"] = round(time.monotonic() - clock, 3)
        run_dir = work / "run"
        argv = [str(bindir / "srbl"), *case["command"], "--workspace", str(workspace), "--soroban-lean",
                str(ctx["library"]), "--out", str(run_dir), "--json", *spec_args, *arm_flags(arm, args, root)]
        receipt["command"] = norm(argv)
        clock = time.monotonic()
        with (dest / "srbl.stdout.json").open("w") as stdout, (dest / "srbl.stderr.log").open("w") as stderr:
            proc = subprocess.run(argv, cwd=work, env=env, stdout=stdout, stderr=stderr,
                                  timeout=case.get("timeout_seconds", 1800))
        timing["phases"]["srbl"] = round(time.monotonic() - clock, 3)
        outcome["exit_code"] = proc.returncode
        result = json.loads((dest / "srbl.stdout.json").read_text() or "{}")
        repository = json.loads((run_dir / "repository.json").read_text()) if (run_dir / "repository.json").is_file() else {}
        outcome["status"] = result.get("status")
        outcome["rows"] = norm(rows_from(result, repository))
        index = (result.get("repository") or {}).get("endpoint_index") or {}
        outcome["translation"] = translation_counts(index)
        outcome["sdk"] = norm((repository.get("sdk_semantics") or {}).get("packages", {}))
        provider = result.get("provider") or {}
        if provider:
            events = provider.get("events", [])
            receipt["provider"] = dict(
                provider=provider.get("provider"), requests=provider.get("requests"), skills=provider.get("skills"),
                model=provider.get("model"), config=provider.get("config"),
                estimated_usd=provider.get("estimated_usd"), limits=provider.get("limits"),
                events=[{k: e.get(k) for k in ("stage", "status", "attempt", "request_sha256", "response_sha256",
                                                 "estimated_usd", "tokens", "skills") if k in e} for e in events])
            timing["provider_seconds"] = round(provider.get("elapsed") or 0, 3)
            journal = run_dir / "queue" / "router.json"
            if journal.is_file():
                shutil.copyfile(journal, dest / "provider-transcript.json")
        if run_dir.is_dir():
            shutil.copytree(run_dir, dest / "run", symlinks=True)
    except (EvalError, OSError, ValueError, subprocess.SubprocessError) as error:
        outcome["error"] = norm(f"{type(error).__name__}: {error}")
    finally:
        if not args.keep_work:
            shutil.rmtree(work, ignore_errors=True)
    expect = arm_expectation(case, args.replay_arm if arm == JOURNAL_ARM else arm)
    failures, _ = evaluate(expect, outcome, exhaustive_default=arm == "offline")
    if "error" in outcome:
        failures.insert(0, outcome["error"])
    # An arm's goal replaces the case goal: it states what catching the issue means for that arm.
    # The journal arm replays another arm, so that arm's goal applies.
    goal_arm = args.replay_arm if arm == JOURNAL_ARM else arm
    goal = case.get("arm_goal", {}).get(goal_arm, case.get("goal"))
    goal_failures = evaluate(goal, outcome)[0] if goal else None
    receipt.update(exit_code=outcome["exit_code"], status=outcome["status"], rows=outcome["rows"],
                   translation=outcome.get("translation", {}), tags=sorted(case.get("tags", [])),
                   sdk=outcome.get("sdk", {}),
                   expect=dict(passed=not failures, failures=failures),
                   goal=None if goal is None else dict(met=not goal_failures and "error" not in outcome,
                                                       failures=goal_failures))
    if "error" in outcome:
        receipt["error"] = outcome["error"]
    timing["phases"]["total"] = round(sum(timing["phases"].values()), 3)
    write(dest / "receipt.json", receipt)
    write(dest / "timing.json", timing)
    print(f"[{arm}] {case['id']}: {'pass' if not failures else 'FAIL'}"
          + ("" if goal is None else f", goal {'met' if receipt['goal']['met'] else 'unmet'}"), flush=True)
    return receipt, timing


# ---------------------------------------------------------------- reports

def summarize(receipts, environment):
    by_case = {}
    for r in receipts:
        by_case.setdefault(r["case"], {})[r["arm"]] = r
    added = {}
    for case, arms in by_case.items():
        base = arms.get("offline")
        for arm, r in arms.items():
            if arm == "offline" or base is None:
                continue
            def view(rows):
                return {(x["id"], x["status"], x.get("disposition"), x.get("review")) for x in rows}
            before, after = view(base["rows"]), view(r["rows"])
            added[f"{arm}/{case}"] = dict(new_or_changed=sorted(map(list, after - before)),
                                         lost=sorted(map(list, before - after)),
                                         goal_offline=None if base["goal"] is None else base["goal"]["met"],
                                         goal_arm=None if r["goal"] is None else r["goal"]["met"])
    rows = [dict(case=r["case"], arm=r["arm"], exit_code=r["exit_code"], status=r["status"],
                 passed=r["expect"]["passed"], goal=None if r["goal"] is None else r["goal"]["met"],
                 verdicts={x["operation"] or x["id"]: x["status"] for x in r["rows"]},
                 requests=(r.get("provider") or {}).get("requests", 0),
                 estimated_usd=(r.get("provider") or {}).get("estimated_usd"),
                 tokens=sum(sum((e.get("tokens") or {}).values()) for e in (r.get("provider") or {}).get("events", [])),
                 receipt_sha256=digest(canonical(r).encode()))
            for r in receipts]
    return dict(format=SUMMARY_FORMAT, environment=environment, cases=rows,
                passed=sum(r["passed"] for r in rows), failed=sum(not r["passed"] for r in rows),
                goals_met=sum(r["goal"] is True for r in rows), goals_unmet=sum(r["goal"] is False for r in rows),
                provider_delta=added, exit_code=0 if all(r["passed"] for r in rows) else 1)


def markdown(summary):
    lines = ["# srbl eval summary", "",
             f"Wheel `{summary['environment']['wheel_sha256'][:16]}`, commit "
             f"`{summary['environment']['source']['commit'][:12]}`"
             + (" (dirty)" if summary["environment"]["source"]["dirty"] else ""), "",
             "| Case | Arm | Exit | Expectations | Goal | Verdicts | Requests | Est. USD | Tokens |",
             "|---|---|---:|---|---|---|---:|---:|---:|"]
    for r in summary["cases"]:
        verdicts = ", ".join(f"{k}={v}" for k, v in sorted(r["verdicts"].items()))
        goal = "-" if r["goal"] is None else "met" if r["goal"] else "unmet"
        usd = "-" if r["estimated_usd"] is None else f"{r['estimated_usd']:.4f}"
        lines.append(f"| {r['case']} | {r['arm']} | {r['exit_code']} | {'pass' if r['passed'] else 'FAIL'} | "
                     f"{goal} | {verdicts} | {r['requests']} | {usd} | {r['tokens'] or '-'} |")
    lines += ["", f"{summary['passed']} passed, {summary['failed']} failed; "
              f"goals met {summary['goals_met']}, unmet {summary['goals_unmet']}.", ""]
    if summary["provider_delta"]:
        lines += ["## Provider arms against offline", ""]
        for key, d in sorted(summary["provider_delta"].items()):
            lines.append(f"- {key}: {len(d['new_or_changed'])} new or changed verdicts, {len(d['lost'])} lost; "
                         f"goal offline {d['goal_offline']}, with provider {d['goal_arm']}")
        lines.append("")
    return "\n".join(lines)


def junit(receipts):
    suite = ET.Element("testsuite", name="srbl.evals")
    count = failures = skipped = 0
    for r in receipts:
        case = ET.SubElement(suite, "testcase", classname=f"srbl.evals.{r['arm']}", name=r["case"])
        count += 1
        if not r["expect"]["passed"]:
            failures += 1
            ET.SubElement(case, "failure", message="expectation mismatch").text = "\n".join(r["expect"]["failures"])
        if r["goal"] is not None:
            goal = ET.SubElement(suite, "testcase", classname=f"srbl.evals.{r['arm']}.goal", name=r["case"])
            count += 1
            if not r["goal"]["met"]:
                skipped += 1
                ET.SubElement(goal, "skipped", message="goal unmet").text = "\n".join(r["goal"]["failures"] or [])
    suite.set("tests", str(count))
    suite.set("failures", str(failures))
    suite.set("skipped", str(skipped))
    ET.indent(suite)
    return ET.tostring(suite, encoding="unicode") + "\n"


# ---------------------------------------------------------------- acceptance

def load_acceptance(path):
    data = json.loads(path.read_text())
    need(isinstance(data, dict) and data.get("format") == ACCEPTANCE_FORMAT and isinstance(data.get("steps"), list)
         and data["steps"], f"expected {ACCEPTANCE_FORMAT} with steps")
    ids = set()
    for step in data["steps"]:
        need(isinstance(step, dict) and {"id", "title", "tag", "suites", "expected"} <= set(step)
             <= {"id", "title", "tag", "suites", "expected", "min_cases", "pending", "note", "require", "corpora",
                 "arms", "repeat", "procedure"}
             and set(step.get("arms", ["offline"])) <= {*ARMS, JOURNAL_ARM} and step.get("arms", ["offline"])
             and type(step.get("repeat", 1)) is int and 1 <= step.get("repeat", 1) <= 3
             and step.get("require", "goals") in ("goals", "expectations")
             and all(isinstance(c, str) for c in step.get("corpora", []))
             and step["id"] not in ids and step["expected"] in ("met", "unmet")
             and set(step["suites"]) <= {"public", "private"} and step["suites"],
             f"invalid acceptance step {step.get('id')}")
        ids.add(step["id"])
    return data


def acceptance_cases(definition):
    """Tagged cases per suite. A private suite without a case directory contributes nothing."""
    cases = []
    for suite in sorted({s for step in definition["steps"] for s in step["suites"]}):
        tags = {step["tag"] for step in definition["steps"] if suite in step["suites"]}
        try:
            cases += discover(suite, set(), tags=tags)
        except EvalError as error:
            if suite == "private" and "no case directory" in str(error):
                continue
            raise
    ids = [c["id"] for c in cases]
    need(len(ids) == len(set(ids)), "duplicate case id across suites")
    return cases


def acceptance_jobs(definition, cases):
    """(case, arm, repetition) for every tagged case under each step's arms."""
    jobs = []
    for case in cases:
        plan = {}
        for step in definition["steps"]:
            if step["tag"] in case.get("tags", []) and case["_suite"] in step["suites"]:
                for arm in step.get("arms", ["offline"]):
                    plan[arm] = max(plan.get(arm, 1), step.get("repeat", 1))
        jobs += [(case, arm, rep) for arm in (*ARMS, JOURNAL_ARM) if arm in plan
                 and (arm in case["arms"] or arm == JOURNAL_ARM)
                 for rep in range(1, plan[arm] + 1)]
    return jobs


def acceptance_report(definition, receipts, repeats=None):
    """`repeats` maps (arm, case) to the canonical receipts of each repetition."""
    steps = []
    repeats = repeats or {}
    for step in definition["steps"]:
        arms = step.get("arms", ["offline"])
        mine = [r for r in receipts if step["tag"] in r.get("tags", []) and r["suite"] in step["suites"]
                and r["arm"] in arms]
        need_cases = step.get("min_cases", 1)
        reasons = []
        if len(mine) < need_cases:
            reasons.append(f"{len(mine)} tagged cases, need {need_cases}")
        if step.get("repeat", 1) > 1:
            for r in mine:
                runs = repeats.get((r["arm"], r["case"]), [])
                if len(runs) < step["repeat"]:
                    reasons.append(f"{r['suite']} case {r['arm']}/{r['case']}: {len(runs)} of {step['repeat']} repetitions")
                elif len(set(runs)) != 1:
                    reasons.append(f"{r['suite']} case {r['arm']}/{r['case']}: receipts differ across repetitions")
        reasons += [f"{r['suite']} case {r['arm']}/{r['case']}: expectations failed" for r in mine if not r["expect"]["passed"]]
        if step.get("require", "goals") == "goals":
            reasons += [f"{r['suite']} case {r['arm']}/{r['case']}: goal unmet" for r in mine
                        if r["goal"] is not None and not r["goal"]["met"]]
        reasons += [f"{r['suite']} case {r['arm']}/{r['case']}: {r['error']}" for r in mine if r.get("error")]
        table = None
        if step.get("corpora"):
            # Counts come from this run's receipts, never from recorded numbers.
            table = {}
            for corpus in step["corpora"]:
                runs = [r for r in mine if f"corpus:{corpus}" in r.get("tags", []) and not r.get("error")]
                if not runs:
                    reasons.append(f"corpus {corpus}: no fresh run")
                counts = Counter()
                for r in runs:
                    counts.update(r.get("translation", {}))
                table[corpus] = dict(endpoints=sum(counts.values()),
                                     **{k: counts.get(k, 0) for k in TRANSLATION_CATEGORIES},
                                     other={k: v for k, v in sorted(counts.items()) if k not in TRANSLATION_CATEGORIES},
                                     evidence=[f"{r['arm']}/{r['case']}/receipt.json" for r in runs])
        actual = "unmet" if reasons else "met"
        steps.append(dict(id=step["id"], title=step["title"], expected=step["expected"], actual=actual,
                          as_expected=actual == step["expected"] or (step["expected"] == "unmet" and actual == "met"),
                          cases=len(mine), goals_met=sum(bool(r["goal"] and r["goal"]["met"]) for r in mine),
                          pending=step.get("pending"), reasons=reasons,
                          **({"translation": table} if table is not None else {})))
    return dict(format=ACCEPTANCE_FORMAT + "-result", steps=steps, assumptions=[HOST_ASSUMPTION],
                met=sum(s["actual"] == "met" for s in steps), total=len(steps),
                exit_code=0 if all(s["as_expected"] for s in steps) else 1)


def acceptance_markdown(report):
    lines = ["# srbl acceptance", "", "| Step | Expected | Actual | Cases | Goals met | Pending | Reasons |",
             "|---|---|---|---:|---:|---|---|"]
    for s in report["steps"]:
        lines.append(f"| {s['title']} | {s['expected']} | {s['actual']} | {s['cases']} | {s['goals_met']} | "
                     f"{s['pending'] or '-'} | {'; '.join(s['reasons']) or '-'} |")
    for s in report["steps"]:
        if s.get("translation"):
            lines += ["", f"## {s['title']}: endpoints per corpus (this run)", "",
                      "| Corpus | Endpoints | Translated natively | Codec-conditional | Adapter required | Other | Evidence |",
                      "|---|---:|---:|---:|---:|---|---|"]
            for corpus, row in s["translation"].items():
                other = ", ".join(f"{k}={v}" for k, v in row["other"].items()) or "-"
                lines.append(f"| {corpus} | {row['endpoints']} | {row['translated_natively']} | "
                             f"{row['codec_conditional']} | {row['adapter_required']} | {other} | "
                             f"{', '.join(row['evidence']) or '-'} |")
    lines += ["", f"{report['met']} of {report['total']} steps met. "
              + ("Every step is as expected." if not report["exit_code"] else "A step regressed below its expectation."),
              "", "Assumptions:", "", *("- " + a for a in report["assumptions"]), ""]
    return "\n".join(lines)


# ---------------------------------------------------------------- main

def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--out", type=Path, required=True, help="New results directory")
    parser.add_argument("--suite", choices=("public", "private"), default="public")
    parser.add_argument("--acceptance", type=Path, help="Run the tagged cases of an acceptance definition")
    parser.add_argument("--case", action="append", default=[], help="Run only this case id (repeatable)")
    parser.add_argument("--arm", action="append", choices=(*ARMS, JOURNAL_ARM),
                        help="Provider arm (repeatable, default offline). journal replays --replay-from offline")
    parser.add_argument("--replay-from", type=Path,
                        help="Earlier --out whose provider transcripts the journal arm replays")
    parser.add_argument("--replay-arm", default="codex", choices=ARMS[1:],
                        help="Arm of --replay-from to replay; its expectations and goal apply")
    parser.add_argument("--wheel", type=Path, help="Use this wheel instead of building one")
    parser.add_argument("--allow-dirty", action="store_true", help="Build from tracked working files")
    parser.add_argument("--soroban-lean", type=Path, help="Use this primed checkout instead of the cache")
    parser.add_argument("--cache", type=Path, default=Path("~/.cache/srbl-evals").expanduser())
    parser.add_argument("--seed-lake", type=Path, default=os.environ.get("SRBL_HOME"),
                        help="Checkout whose .lake seeds a new primed library")
    parser.add_argument("--jobs", type=int, default=2, help="Cases in parallel")
    parser.add_argument("--provider-max-usd", type=float, default=2.0, help="Claude estimate cap per case")
    parser.add_argument("--max-requests", type=int, default=20, help="Provider requests per case")
    parser.add_argument("--provider-budget", type=int, default=600, help="Provider seconds per case")
    parser.add_argument("--provider-timeout", type=int, default=120, help="Provider seconds per request")
    parser.add_argument("--provider-skills", choices=("auto", "off", "all"), default="auto",
                        help="Security skills the provider arms load (srbl --skills)")
    parser.add_argument("--codex-model", help="Model for codex arms (srbl --provider-model)")
    parser.add_argument("--codex-config", action="append", default=[], metavar="KEY=VALUE",
                        help="Config override for codex arms (srbl --provider-config, repeatable)")
    parser.add_argument("--keep-work", action="store_true", help="Keep temporary workspaces for debugging")
    args = parser.parse_args(argv)
    arms = args.arm or ["offline"]
    out = args.out.expanduser().resolve()
    need(not out.exists(), f"{out} exists; use a new directory")
    definition = None
    if args.acceptance:
        need(not args.case, "--acceptance selects cases by tag")
        definition = load_acceptance(args.acceptance)
        cases = acceptance_cases(definition)
    else:
        cases = discover(args.suite, set(args.case))
    if any(c["_suite"] == "private" for c in cases) or args.suite == "private":
        need(not inside_repo(out), "private results must be written outside the repository")
    started = time.monotonic()
    timing = dict(started_at=datetime.now(timezone.utc).isoformat(timespec="seconds"))
    if args.wheel:
        wheel, source = args.wheel.resolve(), dict(commit=git("rev-parse", "HEAD"), dirty=None)
    else:
        wheel, source = build_wheel(Path(tempfile.mkdtemp(prefix="srbl-eval-dist-")), args.allow_dirty)
    if args.soroban_lean:
        library = args.soroban_lean.resolve()
        try:
            commit = git("rev-parse", "HEAD", cwd=library)
        except (OSError, subprocess.CalledProcessError):
            commit = None
        library_info = dict(lean_tree_sha256=None, commit=commit)
    else:
        seed = args.seed_lake
        if seed is None:
            seed = next((r for r in sorted(repo_roots()) if (r / ".lake").is_dir()), None)
        library, library_info = prime_library(args.cache.resolve(), seed and Path(seed).resolve(), allow_dirty=args.allow_dirty)
    timing["setup_seconds"] = round(time.monotonic() - started, 3)
    out.mkdir(parents=True)
    environment = dict(wheel=wheel.name, wheel_sha256=digest(wheel.read_bytes()), source=source,
                       library=library_info, runner_sha256=digest(Path(__file__).read_bytes()),
                       suite="acceptance" if definition else args.suite, arms=arms,
                       limits=dict(provider_max_usd=args.provider_max_usd, max_requests=args.max_requests,
                                   provider_budget=args.provider_budget, provider_timeout=args.provider_timeout),
                       provider_skills=args.provider_skills, codex_model=args.codex_model,
                       codex_config=args.codex_config)
    ctx = dict(out=out, wheel=wheel, wheel_sha256=environment["wheel_sha256"], library=library,
               library_info=library_info)
    if definition is not None:
        jobs = acceptance_jobs(definition, cases)
    else:
        jobs = [(c, a, 1) for a in arms for c in cases
                if a in c["arms"] or a == JOURNAL_ARM and args.replay_arm in c["arms"]]
    need(not any(arm == JOURNAL_ARM for _, arm, _ in jobs) or (args.replay_from and args.replay_from.is_dir()),
         "the journal arm needs --replay-from with an earlier output directory")
    with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
        results = list(pool.map(lambda job: run_case(job[0], job[1], args, ctx, job[2]), jobs))
    receipts = [r for (r, _), (_, _, rep) in zip(results, jobs) if rep == 1]
    repeats = {}
    for (r, _), (_, _, rep) in zip(results, jobs):
        repeats.setdefault((r["arm"], r["case"]), []).append(canonical(r))
    timing["cases"] = {f"{r['arm']}/{r['case']}" + (f"~{rep}" if rep > 1 else ""): t
                       for (r, t), (_, _, rep) in zip(results, jobs)}
    timing["total_seconds"] = round(time.monotonic() - started, 3)
    summary = summarize(receipts, environment)
    write(out / "summary.json", summary)
    write(out / "summary.md", markdown(summary) + "\n" + catch_markdown(receipts))
    write(out / "caught.md", catch_markdown(receipts))
    write(out / "junit.xml", junit(receipts))
    write(out / "timing.json", timing)
    print(markdown(summary))
    if definition is not None:
        report = acceptance_report(definition, receipts, repeats)
        report["environment"] = environment
        write(out / "acceptance.json", report)
        write(out / "acceptance.md", acceptance_markdown(report))
        print(acceptance_markdown(report))
        return max(summary["exit_code"], report["exit_code"])
    return summary["exit_code"]


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (EvalError, OSError, subprocess.CalledProcessError) as error:
        print(f"eval setup failed: {error}", file=sys.stderr)
        sys.exit(2)
