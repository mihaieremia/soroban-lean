"""User-facing commands for local staged verification and proof history."""
import os
from pathlib import Path

from . import parallelism
from .execution import require
from .pipeline import read

COMMANDS = {
    "prove-reviewed": "Freeze and check supported source and model projections from repository evidence offline",
    "prove-open": "Experimental: ask a provider for Lean proofs of frozen reviewed claims, credited only after clean replay",
    "transfer": "Verify a two-account transfer with a nested authorization hook",
    "replay": "Recheck a hybrid evidence directory offline",
    "design": "Draft cited source requirements from a local design document",
    "storage-invariant": "Check a storage model against scanned contract effects and prove its invariant",
    "setup": "Check the offline environment and create a source specification",
    "repo": "Discover a trusted Cargo workspace, infer contracts and verify locally with bounded repair",
    "run": "Start a checkpointed local verification run",
    "status": "Inspect a checkpointed run",
    "continue": "Resume a checkpointed run",
    "reset": "Invalidate a stage and later results while retaining previous files",
    "report": "Read a property report and optionally compare it to a prior run",
}


def source_options(sub, *, mixed=False):
    sub.add_argument("--workspace", type=Path, help="Trusted Cargo workspace")
    sub.add_argument("--soroban-lean", type=Path, help="Primed checkout (default SRBL_HOME or cwd)")
    sub.add_argument("--storage-manifest", type=Path, action="append", default=[],
                     help="Use generated storage adapters with a locked project")
    group = sub if mixed else sub.add_mutually_exclusive_group()
    group.add_argument("--rules", type=Path, help="Independent srbl-source-rules-v1 rules")
    group.add_argument("--design", type=Path, help="Local design requirements to bind to the scanned ABI")
    group.add_argument("--spec", type=Path, help="srbl-spec-v1 rules, invariants and endpoint patterns")
    sub.add_argument("--expect", help="Require a matching proof receipt")


def configure(name, sub):
    if name == "prove-reviewed":
        sub.add_argument("--evidence", type=Path, required=True, help="Trusted repository evidence with pinned extraction")
        sub.add_argument("--extended", action="store_true", help="Also check conditional projections and functional specs")
        sub.add_argument("--baseline", type=Path, help="Require every prior frozen claim to replay unchanged")
        sub.add_argument("--supplement", type=Path, help="Optional supplemental discovery directory with offline journal")
        sub.add_argument("--jobs", type=int, choices=range(1, 9), help=parallelism.HELP)
        sub.add_argument("--out", type=Path, required=True)
        return
    if name == "prove-open":
        from .open_proofs import configure as configure_open
        configure_open(sub)
        return
    if name == "transfer":
        from .transfer import configure as configure_transfer
        configure_transfer(sub)
        return
    if name == "replay":
        sub.add_argument("--evidence", type=Path, required=True)
        sub.add_argument("--out", type=Path)
        sub.add_argument("--offline", action="store_true", help="Replay always runs offline")
        sub.add_argument("--jobs", type=int, choices=range(1, 25), help=parallelism.HELP)
        return
    if name in ("storage-invariant", "design"):
        sub.add_argument("--out", type=Path, required=True)
        if name == "design":
            sub.add_argument("--document", type=Path, required=True)
            sub.add_argument("--scan", type=Path, help="Existing workspace scan report.json")
        else:
            sub.add_argument("--workspace", type=Path, required=True)
            sub.add_argument("--package", help="Select one contract in a multi-package workspace")
            sub.add_argument("--spec", type=Path, required=True)
            sub.add_argument("--soroban-lean", type=Path, default=Path(os.environ.get("SRBL_HOME", ".")))
        return
    if name == "setup":
        sub.add_argument("--workspace", type=Path, default=Path.cwd())
        sub.add_argument("--soroban-lean", type=Path, default=Path(os.environ.get("SRBL_HOME", ".")))
        sub.add_argument("--out", type=Path, help="Default WORKSPACE/.srbl/source")
        return
    if name in ("run", "repo"):
        if name == "repo":
            from .repository import configure as configure_repo
            configure_repo(sub)
        else:
            source_options(sub, mixed=True)
        sub.add_argument("--knowledge", type=Path, help="Local reusable proof strategy index for --auto-repair")
        sub.add_argument("--mode", choices=("offline", "assisted", "hybrid"))
        sub.add_argument("--provider", choices=("offline", "recorded", "claude", "codex"), default="offline")
        sub.add_argument("--responses", type=Path)
        sub.add_argument("--synthetic-root", type=Path)
        sub.add_argument("--previous", type=Path, help="Reuse matching proof candidates after fresh checks")
        sub.add_argument("--auto-repair", action="store_true")
        sub.add_argument("--freeform-proofs", action="store_true",
                         help="Experimental: after tactic repair, let the provider return Lean proof bodies for frozen statements")
        sub.add_argument("--independent-judge", action="store_true")
        sub.add_argument("--provider-max-usd", type=float, help="Claude subscription usage estimate cap")
        sub.add_argument("--max-requests", type=int, default=32)
        sub.add_argument("--skills", choices=("auto", "off", "all"), default="auto",
                         help="Security skills sent to providers: by stage and trigger (auto), none, or every stage skill")
        sub.add_argument("--replay-journal", type=Path,
                         help="Replay a recorded provider journal (router.json) offline, matched by request digest")
        sub.add_argument("--provider-model", help="Codex model (default gpt-5.6-sol), passed as codex exec -m and recorded in the journal")
        sub.add_argument("--provider-config", action="append", default=[], metavar="KEY=VALUE",
                         help="Codex config override after the pinned daybreak=true, passed as codex exec -c and recorded (repeatable)")
        sub.add_argument("--skill", action="append", default=[], metavar="NAME",
                         help="Always load this security skill for its stages (repeatable)")
        sub.add_argument("--require-coverage", action="store_true", help="Reject excluded methods")
        sub.add_argument("--out", type=Path, required=name != "repo",
                         help="Fresh evidence directory (repo defaults to .srbl/runs under cwd)")
    else:
        sub.add_argument("directory", type=Path)
    if name == "repo":
        sub.add_argument("--strict", action="store_true",
                         help="Require implementation, SDK, compiled and host evidence for every claim")
        sub.add_argument("--draft-intent", action="store_true",
                         help="Ask the provider for intended storage relations from the interface alone")
        sub.add_argument("--intent-note", type=Path, help="Optional design note for --draft-intent")
        sub.set_defaults(repository=True, mode="offline", auto_repair=True, require_coverage=True, max_requests=20)
        return
    if name == "report":
        sub.add_argument("--strict", action="store_true", help="Check a strict repository receipt and current dependency pins")
        sub.add_argument("--previous", type=Path, help="Earlier source run to compare")
        sub.add_argument("--require-source", action="store_true",
                         help="Require replayed source claims for every selected endpoint and requirement")
        sub.add_argument("--require-accounting", action="store_true",
                         help="Fail CI for unassessed storage or unproved accounting claims")
    if name in ("run", "continue", "reset"):
        from .session import STAGES
        if name == "reset":
            sub.add_argument("--stage", choices=STAGES, required=True)
            return
        sub.add_argument("--stop-after", choices=STAGES)
        sub.add_argument("--attempts", type=int, default=1 if name == "run" else None)
        sub.add_argument("--budget", type=int, default=3600 if name == "run" else None,
                         help="Total seconds per stage")
        sub.add_argument("--timeout", type=int, default=3600 if name == "run" else None,
                         help="Maximum seconds per attempt")
        sub.add_argument("--jobs", type=int, choices=range(1, 25),
                         help=parallelism.HELP if name == "run" else "Override saved proof workers")


def source_dir(directory):
    directory = directory.resolve()
    if (directory / "source.json").is_file():
        return directory
    from .session import status
    source = status(directory).get("source")
    require(source, "session has no current source report")
    return Path(source).parent


def execute(args):
    if args.command in ("run", "repo", "prove-reviewed"):
        args.jobs = parallelism.proof_jobs(args)
    if args.command == "prove-reviewed":
        from .reviewed_workflow import execute as prove_reviewed
        return prove_reviewed(args)
    if args.command == "prove-open":
        from .open_proofs import execute as prove_open
        return prove_open(args)
    if args.command == "transfer":
        from .transfer import verify
        return verify(args)
    if args.command == "replay":
        from .hybrid import replay
        return replay(args)
    if args.command == "design":
        from .design import infer
        return infer(args.document, args.out, args.scan)
    if args.command == "storage-invariant":
        from .storage_workflow import verify
        return verify(args)
    if args.command == "setup":
        from .setup_source import setup
        return setup(args.workspace, args.soroban_lean, args.out or args.workspace / ".srbl/source")
    if args.command == "report" and getattr(args, "strict", False):
        from .correspondence import inspect
        from .hybrid import _receipt
        from .hybrid_session import current
        require(not (args.previous or args.require_source or args.require_accounting),
                "use --strict independently of other report selectors")
        folder = current(args.directory)
        return inspect(folder, _receipt(folder))
    if args.command in ("report", "status", "continue") and (args.directory / "hybrid-session.json").exists():
        from . import hybrid_session
        if args.command == "continue":
            return hybrid_session.resume(args)
        if args.command == "status":
            return hybrid_session.load(args.directory.resolve())
        from .hybrid import _comparison, _receipt
        report = _receipt(hybrid_session.current(args.directory))
        check_source = getattr(args, "require_source", False)
        check_accounting = getattr(args, "require_accounting", False)
        if check_source or check_accounting:
            from .repository_report import accounting, assurance
            require("repository" in report and not args.previous, "coverage checks require a single repository run")
            result = dict(requirement_status=report["status"], receipt=report["sha256"])
            code = report["exit_code"]
            if check_accounting:
                result["accounting"] = accounting(report)
                code = code or dict(listed_claims_proved=0, incomplete=3, refuted=1)[result["accounting"]["status"]]
            if check_source:
                evidence = assurance(report)
                result["assurance"] = evidence
                targets = set(evidence["endpoints"])
                complete = bool(targets) and not evidence["without_source"] and all(
                    row["entrypoints"] and all(t in targets and row["id"] in evidence["endpoints"][t]["source"]
                                               for t in row["entrypoints"]) for row in report["obligations"])
                complete = complete and not any(evidence["counts"][k] for k in ("adapter", "model", "unresolved"))
                result["source_status"] = "listed_claims_proved" if complete else "incomplete"
                code = code or (0 if complete else 3)
            return dict(result, exit_code=code)
        if args.previous:
            old = _receipt(hybrid_session.current(args.previous))
            matched = (_comparison(report, hybrid_session.current(args.directory)) ==
                       _comparison(old, hybrid_session.current(args.previous)))
            return dict(report, comparison={"match": matched})
        return report
    if args.command == "report":
        require(not getattr(args, "require_source", False), "source coverage requires repository evidence")
        require(not getattr(args, "require_accounting", False), "accounting requires repository evidence")
        folder = source_dir(args.directory)
        report = read(folder / "report.json")
        if args.previous:
            from .history import compare
            report["comparison"] = compare(read(source_dir(args.previous) / "source.json"),
                                           read(folder / "source.json"))
        return report
    from . import session
    if args.command in ("run", "repo", "continue"):
        require(all(v is None or v > 0 for v in (args.attempts, args.budget, args.timeout)),
                "attempts, budget and timeout must be positive")
    if args.command in ("run", "repo"):
        if args.command == "repo":
            from .repository import discover
            args.workspace = discover(args.workspace or Path.cwd())
            if args.mode != "offline":
                args.independent_judge = True
        args.workspace = args.workspace or Path.cwd()
        args.soroban_lean = args.soroban_lean or Path(os.environ.get("SRBL_HOME", "."))
        if args.mode:
            from .hybrid import start
            return start(args)
        require(not any((args.responses, args.previous, args.synthetic_root, args.auto_repair, args.knowledge,
                         args.independent_judge, args.provider != "offline", args.max_requests != 32, args.provider_max_usd is not None)),
                "select --mode to use orchestration options")
        require(sum(bool(v) for v in (args.rules, args.spec, args.design)) <= 1,
                "combining --design and --spec requires --mode")
        return session.start(args)
    if args.command == "continue":
        return session.resume(args.directory, jobs=args.jobs, stop_after=args.stop_after,
                              attempts=args.attempts, budget=args.budget, timeout=args.timeout)
    if args.command == "reset":
        return session.reset(args.directory, args.stage)
    return session.status(args.directory)
