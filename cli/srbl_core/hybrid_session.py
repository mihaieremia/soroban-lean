"""Resumable hybrid runs. Retain each attempt and reuse validated proposals."""
from argparse import Namespace
from pathlib import Path
import shutil

from .demo import new_run, offline
from .evidence import fingerprint
from .execution import digest, require, write_json
from .pipeline import ERRORS, read
from .session import _lock

FORMAT = "srbl-hybrid-session-v1"
PATHS = ("workspace", "soroban_lean", "spec", "design", "responses", "synthetic_root", "previous", "knowledge", "authorization")
OPTIONS = ("mode", "provider", "attempts", "budget", "timeout", "jobs", "max_requests",
           "auto_repair", "independent_judge", "require_coverage", "provider_max_usd", "scan_timeout",
           "freeform_proofs")


def _save(base, state):
    temp = base / ".hybrid-session.tmp"
    write_json(temp, dict(state, sha256=fingerprint(state)))
    temp.replace(base / "hybrid-session.json")


def load(base):
    state = read(base / "hybrid-session.json")
    pin = state.pop("sha256")
    require(pin == fingerprint(state) and state["format"] == FORMAT and state["directory"] == str(base),
            "hybrid session changed or moved")
    return state


def current(base):
    base = base.resolve()
    return base / load(base)["attempts"][-1]["path"] if (base / "hybrid-session.json").exists() else base


def _advance(base, state, args):
    from .hybrid import _execute
    history = state["attempts"]
    previous = base / history[-1]["path"] if history else None
    target = base / f"restart-{len(history)}" if history else base
    if previous:
        target.mkdir()
        journal = previous / "queue/router.json"
        if journal.exists():
            (target / "queue").mkdir()
            shutil.copyfile(journal, target / "queue/router.json")
        if (previous / "hybrid.json").is_file():
            args.previous_attempt = previous
    item = dict(path=str(target.relative_to(base)), status="running")
    history.append(item)
    state["status"] = "running"
    _save(base, state)
    try:
        report = _execute(args, target)
    except ERRORS as error:
        item.update(status="interrupted", diagnostic=str(error))
        state["status"] = "interrupted"
        _save(base, state)
        raise
    item.update(status=report["status"], exit_code=report["exit_code"], receipt=report["sha256"])
    state["status"] = item["status"]
    _save(base, state)
    return report


def start(args):
    from .hybrid import _inputs
    offline()
    base = new_run(args.out)
    config = {k: getattr(args, k, None) for k in OPTIONS}
    config["strict"] = getattr(args, "strict", False)
    config["repo_packages"] = getattr(args, "repo_packages", [])
    config["repository"] = getattr(args, "repository", False)
    config["effects"] = getattr(args, "effects", None) or "text"
    for key in PATHS:
        value = getattr(args, key, None)
        config[key] = str(value.resolve()) if value else None
    with _lock(base):
        state = dict(format=FORMAT, directory=str(base), config=config, attempts=[],
                     authorization_sha256=digest(args.authorization) if config["authorization"] else None,
                     inputs=_inputs(args, base), responses=digest(args.responses) if args.responses else None)
        return _advance(base, state, args)


def resume(options):
    from .hybrid import _inputs
    offline()
    base = options.directory.resolve()
    with _lock(base):
        state = load(base)
        require(state["status"] not in ("satisfied", "failed"), "completed run, use replay or --previous")
        require(not options.stop_after, "hybrid continuation checks all remaining obligations")
        cfg = state["config"]
        for key in ("attempts", "jobs", "budget", "timeout"):
            if getattr(options, key) is not None:
                cfg[key] = getattr(options, key)
        require(1 <= cfg["attempts"] <= 12, "invalid attempt count")
        cfg.setdefault("repository", False)
        cfg.setdefault("effects", "text")
        cfg.setdefault("knowledge", None)
        cfg.setdefault("authorization", None)
        args = Namespace(**cfg)
        for key in PATHS:
            if cfg[key]:
                setattr(args, key, Path(cfg[key]))
        from .strategy_provenance import validate_directory
        validate_directory(args)
        require((digest(args.authorization) if args.authorization else None) == state.get("authorization_sha256"),
                "provider authorization changed, use a fresh run")
        require(_inputs(args, base) == state["inputs"] and
                (digest(args.responses) if args.responses else None) == state["responses"],
                "session inputs changed, use a fresh run")
        return _advance(base, state, args)
