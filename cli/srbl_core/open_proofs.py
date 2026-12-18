"""Close frozen reviewed claims with free-form provider proofs (experimental, opt-in).

Input is a `prove-reviewed` output directory. Each claim folder holds the
frozen statement (`frozen.json`) and the Lean inputs SRBL rendered for it
(`lean/inputs.json`). Only the proof text may come from a provider. A claim is
credited only after `reviewed_replay.check` (freeze, proof and replay in fresh
Lean processes with the axiom audits) and a second independent check from
scratch both pass with the statement's elaborated type unchanged. The parent
run's verdict never changes: results go to a separate `open-proofs.json`.
"""
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess

from . import aeneas_module, freeform_proof, reviewed_replay
from .demo import new_run, offline
from .evidence import fingerprint
from .execution import CheckError, require, write_json
from .pipeline import read

FAILURES = (CheckError, OSError, subprocess.TimeoutExpired)

FORMAT = "srbl-open-proofs-v1"


def configure(sub):
    sub.add_argument("--reviewed", type=Path, required=True, help="prove-reviewed output directory")
    sub.add_argument("--out", type=Path, required=True, help="Fresh output directory")
    sub.add_argument("--soroban-lean", type=Path, help="Primed checkout (default SRBL_HOME or cwd)")
    sub.add_argument("--claim", action="append", default=[], help="Only these claim folders (repeatable)")
    sub.add_argument("--reprove", action="store_true",
                     help="Calibration: also attempt claims that already have a template proof, withholding it")
    sub.add_argument("--provider", choices=("offline", "recorded", "claude", "codex"), default="offline")
    sub.add_argument("--responses", type=Path, help="Recorded responses (provider recorded)")
    sub.add_argument("--replay-journal", type=Path, help="Replay a recorded router.json offline")
    sub.add_argument("--synthetic-root", type=Path, help="Isolated directory that contains --reviewed")
    sub.add_argument("--provider-model")
    sub.add_argument("--provider-config", action="append", default=[], metavar="KEY=VALUE")
    sub.add_argument("--skills", choices=("auto", "off", "all"), default="auto")
    sub.add_argument("--skill", action="append", default=[], metavar="NAME")
    sub.add_argument("--attempts", type=int, default=3, help="Provider proof attempts per claim (1-8)")
    sub.add_argument("--max-requests", type=int, default=12)
    sub.add_argument("--budget", type=int, default=1800, help="Cumulative provider seconds")
    sub.add_argument("--timeout", type=int, default=300, help="Provider seconds per request")


def _router(args, out):
    from .routing import Router
    queue = out / "queue"
    if args.replay_journal:
        require(args.provider == "offline", "--replay-journal replays offline: use --provider offline")
        queue.mkdir(parents=True)
        shutil.copyfile(args.replay_journal, queue / "router.json")
        return Router(queue)
    root = None
    if args.provider in ("claude", "codex"):
        require(args.synthetic_root and args.synthetic_root.is_dir(), "supply an isolated --synthetic-root")
        root = args.synthetic_root.resolve()
        require(args.reviewed.resolve().is_relative_to(root), "--reviewed outside synthetic root")
    private = [p for p in (Path.home(), root, args.soroban_lean) if p is not None]

    def permit(stage, packet):
        body = json.dumps(packet)
        return stage == freeform_proof.STAGE and not any(str(p) in body for p in private)

    return Router(queue, provider=args.provider, responses=args.responses, attempts=1,
                  budget=args.budget, timeout=args.timeout, max_requests=args.max_requests,
                  synthetic_root=root, permit=permit, skills=args.skills, force_skills=args.skill,
                  model=args.provider_model, provider_config=args.provider_config)


def _claims(reviewed, selected, reprove):
    result = read(reviewed / "reviewed.json")
    require(result.get("format") == "srbl-reviewed-projections-v1" and
            result.get("sha256") == fingerprint({k: v for k, v in result.items() if k != "sha256"}),
            "reviewed result changed")
    proved = {Path(r["directory"]).parent.name for r in result["receipts"]}
    folders = sorted(p for p in reviewed.glob("claim-*") if p.is_dir())
    require(not selected or set(selected) <= {p.name for p in folders}, "unknown claim folder")
    for folder in folders:
        if selected and folder.name not in selected:
            continue
        if folder.name in proved and not reprove:
            continue
        yield folder, folder.name in proved


def _subject(folder):
    """The frozen statement and SRBL's rendered prelude, cross-checked against their pins."""
    frozen = read(folder / "frozen.json")
    require(isinstance(frozen, dict) and frozen.get("format") == "srbl-frozen-functional-claim-v1"
            and all(isinstance(frozen.get(k), str) for k in ("statement", "statement_sha256", "target", "sha256"))
            and isinstance(frozen.get("bindings"), dict), "unexpected frozen claim")
    inputs_path = folder / "lean" / "inputs.json"
    if inputs_path.is_file():
        inputs = read(inputs_path)
        require(isinstance(inputs, dict) and isinstance(inputs.get("prelude"), str)
                and isinstance(inputs.get("statements"), dict) and len(inputs["statements"]) == 1,
                "expected one frozen statement and its prelude")
        (name, statement), = inputs["statements"].items()
        prelude = inputs["prelude"]
    else:
        receipt_path = folder / "receipt.json"
        require(receipt_path.is_file(), "expected lean/inputs.json or receipt.json in claim folder")
        receipt = read(receipt_path)
        name = receipt.get("name") or ""
        statement = frozen["statement"]
        mod_dir = frozen["bindings"].get("module_dir")
        require(isinstance(name, str) and name and isinstance(mod_dir, str) and (Path(mod_dir) / "Funs.lean").is_file(),
                "cannot reconstruct prelude without lean/inputs.json or module_dir")
        crate_ns = frozen["target"].split("::", 1)[0].replace("-", "_")
        prelude = aeneas_module.elaborate_single(Path(mod_dir), crate_ns=crate_ns).prelude
    require(statement == frozen["statement"] and
            sha256(statement.encode()).hexdigest() == frozen["statement_sha256"],
            "statement differs from the frozen claim")
    require(frozen["bindings"].get("prelude_sha256") == sha256(prelude.encode()).hexdigest(),
            "prelude differs from the frozen claim")
    return frozen, name, statement, prelude


def _attempt(library, folder, frozen, name, statement, prelude, router, attempts, *, extra_ctx=None):
    row = dict(claim=folder.name, target=frozen["target"], scope=frozen["scope"], theorem=name,
               frozen_sha256=frozen["sha256"], statement_sha256=frozen["statement_sha256"])
    try:
        expected = reviewed_replay.freeze(library, folder / "statement", prelude=prelude,
                                          statements={name: statement})
    except FAILURES as error:
        # No provider request for a statement that does not elaborate.
        return dict(row, status="statement_blocked", reason=str(error)[:600])
    row["statement_type_sha256"] = expected[name]
    counter = iter(range(1, 100))

    def check(body):
        directory = folder / f"attempt-{next(counter)}"
        try:
            receipt = reviewed_replay.check(library, directory, prelude=prelude,
                                            statements={name: statement}, proofs={name: "by\n" + body})
        except FAILURES as error:
            log = next((directory / s / "lean.log" for s in ("replay", "proof", "freeze")
                        if (directory / s / "lean.log").is_file()), None)
            text = log.read_text(errors="replace") if log else ""
            raise CheckError(freeform_proof.diagnostics(text) or str(error)[:600]) from error
        require(receipt["statement_sha256"] == expected and
                receipt["statement_text_sha256"][name] == frozen["statement_sha256"],
                "elaborated statement differs from the frozen statement")
        return dict(directory=directory.name, receipt_sha256=receipt["sha256"])

    extra = extra_ctx or {}
    context = freeform_proof.unified_context(
        prelude,
        statement,
        llbc_effects=extra.get("llbc_effects"),
        arg_validation=extra.get("arg_validation"),
        cross_contract=extra.get("cross_contract"),
    )
    record = freeform_proof.search(router, name, statement, context, check, attempts=attempts)
    write_json(folder / "search.json", record)
    row.update(status="open", attempts=len(record["attempts"]), search="search.json")
    if record["status"] != "candidate_checked":
        return dict(row, reason=record.get("reason", "")[:600])
    # Credit only after an independent check of the accepted text from scratch.
    try:
        final = reviewed_replay.check(library, folder / "final", prelude=prelude,
                                      statements={name: statement}, proofs={name: "by\n" + record["body"]})
        require(final["statement_sha256"] == expected and
                final["statement_text_sha256"][name] == frozen["statement_sha256"],
                "replayed statement differs from the frozen statement")
        reviewed_replay.validate(final)
    except FAILURES as error:
        return dict(row, reason="clean replay failed: " + str(error)[:500])
    return dict(row, status="proved_by_provider", proof_sha256=final["proof_sha256"],
                replay="passed", receipt=final)


def execute(args):
    offline()
    out = new_run(args.out).resolve()
    reviewed = args.reviewed.resolve()
    library = (args.soroban_lean or Path(".")).resolve()
    args.soroban_lean = library
    require(1 <= args.attempts <= 8, "attempts must be between 1 and 8")
    router = _router(args, out)
    llbc_map = {}
    arg_val_rows = []
    cc_graph = None
    for base_dir in (reviewed, reviewed.parent):
        eff_path = base_dir / "effects-llbc.json"
        if eff_path.is_file() and not llbc_map:
            llbc_doc = json.loads(eff_path.read_text())
            llbc_map = llbc_doc.get("endpoints") or {}
        repo_path = base_dir / "repository.json"
        if repo_path.is_file():
            repo_doc = json.loads(repo_path.read_text())
            if not arg_val_rows:
                arg_val_rows = repo_doc.get("arg_validation") or []
            if cc_graph is None:
                cc_graph = repo_doc.get("cross_contract")
    rows = []
    for folder, proved in _claims(reviewed, set(args.claim), args.reprove):
        work = out / folder.name
        work.mkdir()
        try:
            frozen, name, statement, prelude = _subject(folder)
            write_json(work / "frozen.json", frozen)
            target = frozen["target"]
            extra_ctx = {
                "llbc_effects": llbc_map.get(target),
                "arg_validation": [r for r in arg_val_rows if target in (r.get("entrypoints") or [])] or None,
                "cross_contract": cc_graph,
            }
            row = _attempt(library, work, frozen, name, statement, prelude, router, args.attempts, extra_ctx=extra_ctx)
        except FAILURES as error:
            row = dict(claim=folder.name, status="error", reason=str(error)[:600])
        row["template_proved"] = proved
        rows.append(row)
        write_json(out / "partial.json", rows)
    counts = {}
    for row in rows:
        counts[row["status"]] = counts.get(row["status"], 0) + 1
    result = dict(format=FORMAT, reviewed=str(reviewed), reviewed_sha256=read(reviewed / "reviewed.json")["sha256"],
                  reprove=args.reprove, counts=counts, claims=rows, provider=router.summary(),
                  correspondence="open", intent="inferred")
    result["sha256"] = fingerprint(result)
    write_json(out / "open-proofs.json", result)
    (out / "partial.json").unlink(missing_ok=True)
    closed = counts.get("proved_by_provider", 0)
    return dict(result, exit_code=0 if rows and closed == len(rows) else 3)
