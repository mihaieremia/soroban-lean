"""Resumable offline source verification. Only a fresh verifier can issue a verdict."""
from argparse import Namespace
from contextlib import contextmanager
import fcntl
import os
from pathlib import Path
import re
import sys
import tempfile

from . import automatic
from .demo import new_run, offline
from .evidence import fingerprint
from .execution import CheckError, digest, doctor, require, write_json
from .goals import STATUS
from .infer import infer
from .pipeline import read
from .project import cargo_metadata, contract_targets
from .scan import scan_workspace
from .stages import run_stage

STAGES = ("infer", "pre-translate", "translate", "formalize", "prove")
FORMAT = "srbl-session-v1"


def _save(base, state):
    with tempfile.NamedTemporaryFile(dir=base, delete=False) as stream:
        temp = Path(stream.name)
    try:
        write_json(temp, state)
        temp.replace(base / "session.json")
    finally:
        temp.unlink(missing_ok=True)


@contextmanager
def _lock(base):
    with (base / ".session.lock").open("a") as stream:
        try:
            fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as exc:
            raise CheckError("another process is running this session") from exc
        yield


def _load(base):
    state = read(base / "session.json")
    require(state["format"] == FORMAT and state["directory"] == str(base), "wrong session directory or format")
    names = tuple(row["stage"] for row in state["completed"])
    require(names == STAGES[:len(names)], "invalid session stage order")
    return state


def _checkpoint(state, name):
    item = state["completed"][STAGES.index(name)]
    path = Path(item["checkpoint"])
    require(path.is_file() and digest(path) == item["sha256"], f"checkpoint changed, reset {name}")
    doc = read(path)
    require(doc["stage"] == name, "wrong checkpoint stage")
    for rel, pin in doc["files"].items():
        file = path.parent / rel
        require(file.is_file() and digest(file) == pin, f"{file} changed, reset {name}")
    if name == "prove":
        source = path.parent / "run/source.json"
        data = doc["data"]
        report = read(source)
        code = report["exit_code"]
        require(report["format"] == "srbl-source-v1" and type(code) is int and code in (0, 1, 3, 4)
                and report["status"] == STATUS[code] and data == dict(
                    exit_code=code, status=STATUS[code], source=str(source)), "missing verifier verdict")
        if not code:
            expected = state["config"]["expect"]
            pin = fingerprint({k: v for k, v in report.items()
                               if k not in ("directory", "status", "sha256", "exit_code")})
            require(report.get("sha256") == pin and expected in (None, pin), "invalid verifier receipt")
    return doc["data"]


def _args(state):
    config = state["config"]
    return Namespace(design=Path(config["design"]) if config.get("design") else None,
                     **{key: Path(config[key]) if config[key] else None
                        for key in ("workspace", "rules", "spec", "soroban_lean")},
                     storage_manifest=list(map(Path, config["storage_manifest"])),
                     expect=config["expect"], require_coverage=config.get("require_coverage", False),
                     jobs=state["jobs"])


def _inputs(args, base):
    metadata = cargo_metadata(args.workspace, args.workspace / "Cargo.toml")
    root = Path(metadata["workspace_root"])
    lock = root / "Cargo.lock"
    paths = [args.rules, args.spec, args.design, *args.storage_manifest]
    return dict(root=str(root), sources=automatic.workspace_inputs(args.workspace, base),
                lock=digest(lock) if lock.exists() else None,
                bindings={str(p): digest(p) for p in paths if p})


def _infer(args, pins):
    metadata = cargo_metadata(args.workspace, args.workspace / "Cargo.toml")
    candidates = {}
    for package, target in contract_targets(metadata):
        source = Path(target["src_path"]).read_text()
        names = sorted(set(re.findall(r"\bpub\s+fn\s+(\w+)\b", source)))
        candidates[package["name"]] = {name: infer(source, name) for name in names}
    require(candidates, "expected a cdylib workspace member")
    return dict(inputs=pins, candidates=candidates)


def _formalize(args, scan):
    rules = automatic.rules_from(args.rules)
    summary = None
    if args.spec:
        from .spec_input import compile_spec
        rules, summary = compile_spec(read(args.spec), scan)
    storage = automatic.storage_bindings(args.storage_manifest)
    root = Path(scan["workspace"])
    drafts = []
    for package, project in scan["packages"].items():
        if not project["endpoints"]:
            continue
        cfg = project["project"]
        source = (root / cfg["source"]).read_text()
        adapter = storage.get((root / cfg["contract"]).resolve())
        for ep in project["endpoints"]:
            if args.spec and (package, ep["name"]) not in rules:
                continue
            for supplied in rules.get((package, ep["name"]), [None]):
                row = dict(package=package, endpoint=ep["name"])
                drafts.append(row)
                if supplied:
                    row["rule"] = supplied
                    if "unsupported" in supplied:
                        row["diagnostic"] = supplied["unsupported"]
                        continue
                if adapter:
                    row["storage_manifest"] = str(adapter)
                    continue
                try:
                    name, _ = automatic.native_origin(ep)
                    proposal = automatic.propose(source, ep["abi"], name, supplied)
                    if proposal:
                        row.update(property=proposal[0], goal=proposal[1], signature=proposal[2])
                    else:
                        row["diagnostic"] = "no scalar draft"
                except CheckError as error:
                    row["diagnostic"] = str(error)
    return dict(spec=summary, drafts=drafts)


def _worker(base, stage, out):
    offline()
    state = _load(base)
    args = _args(state)
    out.mkdir()
    files = {}
    pins = _inputs(args, base)
    if stage != "infer":
        require(_checkpoint(state, "infer")["inputs"] == pins, "inputs changed, reset infer")
    if stage == "infer":
        data = _infer(args, pins)
    elif stage == "pre-translate":
        require(not args.design or not (args.spec or args.rules or args.storage_manifest),
                "--design needs a separate source run")
        require(not args.spec or not (args.rules or args.storage_manifest),
                "--spec cannot combine with --rules or --storage-manifest")
        automatic.rules_from(args.rules)
        automatic.storage_bindings(args.storage_manifest)
        if args.spec:
            read(args.spec)
        require((args.soroban_lean / "SorobanLean/ProofAudit.lean").is_file(), "set --soroban-lean or SRBL_HOME")
        data = doctor(args.soroban_lean)
        require(all(tool["ok"] for tool in data.values()), "run srbl doctor in the primed checkout")
    elif stage == "translate":
        scan = scan_workspace(Namespace(workspace=args.workspace, package=[], adapter=[],
                                        soroban_lean=args.soroban_lean, timeout=600, out=out / "scan"))
        files["scan/report.json"] = digest(out / "scan/report.json")
        data = dict(report=scan["report"], inventory=scan["status"], counts=scan["counts"])
    elif stage == "formalize":
        scan = Path(_checkpoint(state, "translate")["report"])
        draft_args = Namespace(**vars(args))
        if args.design:
            from .design import infer as infer_design
            infer_design(args.design, out / "design", scan)
            draft_args.spec = out / "design/spec.json"
            for rel in ("design/design.json", "design/spec.json"):
                files[rel] = digest(out / rel)
        data = _formalize(draft_args, read(scan))
        if args.design:
            data["spec_sha256"] = files["design/spec.json"]
    else:
        require(stage == "prove", "unknown session stage")
        args.out = out / "run"
        # Always rebuild from the original inputs, never treat draft artifacts as proofs.
        report = automatic.automatic(args)
        code = report["exit_code"]
        if code == 2:
            raise CheckError(str(report["diagnostics"]))
        if args.design:
            require(report.get("spec_sha256") == _checkpoint(state, "formalize")["spec_sha256"],
                    "design bindings changed, reset formalize")
            for rel in ("run/design/design.json", "run/design/spec.json"):
                files[rel] = digest(out / rel)
        files["run/source.json"] = digest(args.out / "source.json")
        if (args.out / "report.json").is_file():
            files["run/report.json"] = digest(args.out / "report.json")
        data = dict(exit_code=code, status=report["status"], source=str(args.out / "source.json"))
    require(_inputs(args, base) == pins, "inputs changed during stage, reset infer")
    write_json(out / "checkpoint.json", dict(stage=stage, files=files, data=data))


def _advance(base, state, stop_after):
    require(stop_after is None or stop_after in STAGES, "unknown stop stage")
    completed = state["completed"]
    require(len(completed) < len(STAGES), "session finished, reset prove for fresh verification")
    require(stop_after is None or STAGES.index(stop_after) >= len(completed), "stop stage already completed")
    for item in completed:
        _checkpoint(state, item["stage"])
    # Workers reload the current configuration, including resume overrides.
    _save(base, state)
    for stage in STAGES[len(completed):]:
        folder = Path(tempfile.mkdtemp(prefix=stage + "-", dir=base))
        previous = state["pending"]["attempts"] if state["pending"] else []

        def command(number, diagnostics):
            return [sys.executable, "-I", "-c",
                    "import sys; sys.path.insert(0,sys.argv[1]); from pathlib import Path; "
                    "from srbl_core.session import _worker; _worker(Path.cwd(), sys.argv[2], Path(sys.argv[3]))",
                    Path(__file__).resolve().parents[1], stage, folder / str(number)]

        def check(log):
            number = log.stem.removeprefix("attempt-")
            path = folder / number / "checkpoint.json"
            row = dict(stage=stage, checkpoint=str(path), sha256=digest(path))
            _checkpoint(dict(state, completed=[*completed, row]), stage)

        def record(result):
            state.update(status=result["status"], exit_code=result["exit_code"], pending=result)
            if result["status"] == "passed":
                path = folder / str(len(result["attempts"])) / "checkpoint.json"
                result.update(checkpoint=str(path), sha256=digest(path))
                completed.append(result)
                data = _checkpoint(state, stage)
                state.update(status="paused", pending=None)
                if stage == "prove":
                    state.update(data)
                    result.update(status=data["status"], exit_code=data["exit_code"])
            _save(base, state)

        result = run_stage(stage, command, base, folder, previous=previous, checkpoint=record, check=check,
                           **state["limits"])
        if result["exit_code"]:
            record(result)
            break
        if stage == stop_after:
            break
    return state


def start(args):
    workspace = (args.workspace or Path.cwd()).resolve()
    library = (args.soroban_lean or Path(os.environ.get("SRBL_HOME", "."))).resolve()
    config = dict(workspace=str(workspace), soroban_lean=str(library), expect=args.expect,
                  require_coverage=getattr(args, "require_coverage", False),
                  storage_manifest=[str(p.resolve()) for p in args.storage_manifest])
    for key in ("rules", "spec", "design"):
        path = getattr(args, key, None)
        config[key] = str(path.resolve()) if path else None
    base = new_run(args.out)
    limits = {key: getattr(args, key, default) for key, default in
              (("attempts", 1), ("budget", 3600), ("timeout", 3600))}
    state = dict(format=FORMAT, directory=str(base), config=config, jobs=args.jobs, limits=limits,
                 completed=[], pending=None, history=[], status="created", exit_code=0, source=None)
    with _lock(base):
        return _advance(base, state, getattr(args, "stop_after", None))


def resume(directory, *, jobs=None, stop_after=None, attempts=None, budget=None, timeout=None):
    base = Path(directory).resolve()
    with _lock(base):
        state = _load(base)
        state["limits"].update({k: v for k, v in dict(attempts=attempts, budget=budget, timeout=timeout).items()
                                if v is not None})
        if jobs is not None:
            state["jobs"] = jobs
        return _advance(base, state, stop_after)


def reset(directory, stage):
    base = Path(directory).resolve()
    with _lock(base):
        state = _load(base)
        require(stage in STAGES and STAGES.index(stage) <= len(state["completed"]), "stage not reached")
        index = STAGES.index(stage)
        state["history"].append(dict(reset=stage, completed=state["completed"][index:],
                                     pending=state["pending"], source=state["source"]))
        state.update(completed=state["completed"][:index], pending=None, status="reset", exit_code=0, source=None)
        _save(base, state)
        return state


def status(directory):
    """Report historical execution only. This command never issues a receipt."""
    state = _load(Path(directory).resolve())
    for item in state["completed"]:
        data = _checkpoint(state, item["stage"])
        if item["stage"] == "prove":
            require(all(state[k] == v for k, v in data.items()), "verdict changed, reset prove")
    if len(state["completed"]) < len(STAGES):
        require(state["source"] is None and state["status"] not in STATUS.values(), "unexpected verdict")
    return state
