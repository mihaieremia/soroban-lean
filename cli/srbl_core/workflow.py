"""User-facing commands for local staged verification and proof history."""
import os
from pathlib import Path

from .execution import require
from .pipeline import read

COMMANDS = {
    "design": "Draft cited source requirements from a local design document",
    "storage-invariant": "Check a storage model against scanned contract effects and prove its invariant",
    "setup": "Check the offline environment and create a source specification",
    "run": "Start a checkpointed local verification run",
    "status": "Inspect a checkpointed run",
    "continue": "Resume a checkpointed run",
    "reset": "Invalidate a stage and later results while retaining previous files",
    "report": "Read a property report and optionally compare it to a prior run",
}


def source_options(sub):
    sub.add_argument("--workspace", type=Path, help="Trusted Cargo workspace")
    sub.add_argument("--soroban-lean", type=Path, help="Primed checkout (default SRBL_HOME or cwd)")
    sub.add_argument("--storage-manifest", type=Path, action="append", default=[],
                     help="Use generated storage adapters with a locked project")
    group = sub.add_mutually_exclusive_group()
    group.add_argument("--rules", type=Path, help="Independent srbl-source-rules-v1 rules")
    group.add_argument("--design", type=Path, help="Local design requirements to bind to the scanned ABI")
    group.add_argument("--spec", type=Path, help="srbl-spec-v1 rules, invariants and endpoint patterns")
    sub.add_argument("--expect", help="Require a matching proof receipt")


def configure(name, sub):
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
    if name == "run":
        source_options(sub)
        sub.add_argument("--require-coverage", action="store_true", help="Reject excluded methods")
        sub.add_argument("--out", type=Path, required=True)
    else:
        sub.add_argument("directory", type=Path)
    if name == "report":
        sub.add_argument("--previous", type=Path, help="Earlier source run to compare")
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
        sub.add_argument("--jobs", type=int, choices=range(1, 9), default=1 if name == "run" else None)


def source_dir(directory):
    directory = directory.resolve()
    if (directory / "source.json").is_file():
        return directory
    from .session import status
    source = status(directory).get("source")
    require(source, "session has no current source report")
    return Path(source).parent


def execute(args):
    if args.command == "design":
        from .design import infer
        return infer(args.document, args.out, args.scan)
    if args.command == "storage-invariant":
        from .storage_workflow import verify
        return verify(args)
    if args.command == "setup":
        from .setup_source import setup
        return setup(args.workspace, args.soroban_lean, args.out or args.workspace / ".srbl/source")
    if args.command == "report":
        folder = source_dir(args.directory)
        report = read(folder / "report.json")
        if args.previous:
            from .history import compare
            report["comparison"] = compare(read(source_dir(args.previous) / "source.json"),
                                           read(folder / "source.json"))
        return report
    from . import session
    if args.command in ("run", "continue"):
        require(all(v is None or v > 0 for v in (args.attempts, args.budget, args.timeout)),
                "attempts, budget and timeout must be positive")
    if args.command == "run":
        args.workspace = args.workspace or Path.cwd()
        args.soroban_lean = args.soroban_lean or Path(os.environ.get("SRBL_HOME", "."))
        return session.start(args)
    if args.command == "continue":
        return session.resume(args.directory, jobs=args.jobs, stop_after=args.stop_after,
                              attempts=args.attempts, budget=args.budget, timeout=args.timeout)
    if args.command == "reset":
        return session.reset(args.directory, args.stage)
    return session.status(args.directory)
