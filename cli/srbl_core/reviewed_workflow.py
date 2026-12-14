"""Offline compilation of source projections from trusted repository evidence.

The text of a proposal is data. Only local binders can supply Lean terms.
A successful projection never changes the verdict of its parent run.
"""
from argparse import Namespace
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import shutil
import tempfile

from . import hybrid, obligations
from . import diverging_calls
from .demo import new_run, offline
from .evidence import fingerprint
from .execution import digest, require, write_json
from .pipeline import ERRORS, read


def _plan(run, scan, supplement):
    path = run / "plan.json"
    original = read(path)
    obligations._check(original)
    if supplement is None:
        return path, original
    from . import discover_rules, repository
    from .routing import Router
    # Replay only the additional discovery stage, leaving both inputs intact.
    path = supplement.resolve() / "plan.json"
    queue = path.parent / "queue"
    require((queue / "router.json").is_file(), "missing supplemental discovery journal")
    with tempfile.TemporaryDirectory() as scratch:
        shutil.copyfile(queue / "router.json", Path(scratch) / "router.json")
        draft = discover_rules.discover(original, scan, {}, Router(scratch, provider="offline"),
                                        **repository.index_sources(scan))
    require(draft == read(path), "supplemental plan did not replay")
    return path, draft


def _inventory(run, out, supplement):
    report = hybrid._receipt(run)
    repo = report.get("repository", {})
    require("endpoint_index" in repo and "scan/report.json" in report["artifacts"],
            "need pinned repository evidence. Run srbl replay --offline on older evidence first")
    config = Namespace(**{k: Path(v) if v else None for k, v in report["config"].items()})
    require(hybrid._inputs(config, out) == report["inputs"], "changed repository inputs")
    scan = read(run / "scan/report.json")
    require(Path(scan["workspace"]).resolve() == config.workspace.resolve(), "different workspace")
    inventory = {package + "::" + ep["name"]: ep for package, project in scan["packages"].items()
                 for ep in project["endpoints"]}
    require(sorted(inventory) == sorted(repo["inventory"]) == sorted(repo["endpoint_index"]),
            "ABI inventory changed")
    for target, ep in inventory.items():
        require(fingerprint(ep["abi"]) == repo["endpoint_index"][target]["abi_sha256"],
                "different compiled ABI")
        for evidence in ep.get("evidence", []):
            if evidence["mode"] == "native":
                artifact = Path(evidence["artifact"]).resolve()
                llbc = artifact.parent.parent / "contract.llbc"
                for path in (artifact, llbc, *diverging_calls.pins(llbc)):
                    require(path.is_relative_to(run) and
                            str(path.relative_to(run)) in report["artifacts"], "unbound native extraction")
    plan_path, plan = _plan(run, scan, supplement)
    return report, config, scan, plan_path, plan


# Curated source projections. A new review of a different narrative at the
# same endpoint can still receive independent source credit, never attribution
# to these hypotheses. These pins cover the response, including helper references.
_REVIEWED = {
    "backstop::backstop_token": "4afc4f4ce2e1c62ef7b24e8e44fbffac6e6de4a53b3fbb7a2c141ef9db3639ee",
    "backstop::reward_zone": "0580139dcdcf447b0ec5e959d1aef07b685b57cb00d7550369d809bbf45543f7",
    "contracts::get_controller": "9d3a1bf9f5ed556a05562d74d7ac12d1b86aa32145f3279bffb32bc1eea3b52e",
    "contracts::get_total_supply": "3267bddba5be4c277fb9398d6f43696e10d6067d0a552da3544d1d592a5355b9",
    "contracts::set_freeze_status": "e91ccbe23d6039ac06b361fff3fb90de5d8bf2f571cd6664bcde528d138f23cb",
    "factory::is_c_pool": "c21fc3e0f061a2324c22535d5a21d446dbb3cf0c8c7a04d4df859220552d1dfa",
    "pool-factory::is_pool": "81ca9d8bbc3837f37f02d070de63c8742b17b59f145a93160734a69d255dc2e5",
    "pool::propose_admin": "d710eff4658dfe621bd964d9a2395a42299d2a218672d0370367d20ce11f3902"
}


def mapped(record, candidate, endpoint=None):
    if not record.get("hypothesis") or record.get("ai_review", {}).get("status") != "matched":
        return False
    if candidate["scope"] == "model":
        # The model builder verifies its own exact hypothesis and ABI mapping.
        return True
    if candidate["scope"] == "conditional":
        from . import reviewed_claims
        model_pin = candidate["bindings"].get("frozen_model_sha256")
        if model_pin is None or endpoint is None:
            return False
        for model in reviewed_claims.models(record, endpoint):
            frozen = reviewed_claims.freeze(record, endpoint, **{k: model[k] for k in
                ("statement", "scope", "assumptions", "coverage", "bindings")})
            if model_pin == frozen["sha256"]:
                return True
        require(False, "conditional projection references a different frozen model")
    target, = record["entrypoints"]
    return _REVIEWED.get(target) == fingerprint(record["hypothesis"])


def _freeze(target, endpoint, record, candidate):
    from . import reviewed_claims
    fields = {k: candidate[k] for k in ("statement", "scope", "assumptions", "coverage")}
    bindings = dict(candidate["bindings"])
    prelude = sha256(candidate["prelude"].encode()).hexdigest()
    require(bindings.setdefault("prelude_sha256", prelude) == prelude, "different Lean prelude")
    if mapped(record, candidate, endpoint):
        return reviewed_claims.freeze(record, endpoint, bindings=bindings, **fields)
    return reviewed_claims.freeze_source(endpoint, target, bindings=bindings, **fields)


def _prepare(scan, index, plan, out, diagnostics, *, extended=False):
    from . import blend_proofs, comet_proofs, reviewed_claims
    records = defaultdict(list)
    for record in plan["obligations"]:
        obligations._check(record)
        if len(record["entrypoints"]) == 1:
            records[record["entrypoints"][0]].append(record)
    jobs = []
    for target, endpoint in sorted(index.items()):
        if len(records[target]) != 1:
            diagnostics[target].append("Expected one discovery record for this endpoint.")
            continue
        record, = records[target]
        package = target.split("::")[0]
        builders = []
        if package in ("pool", "pool-factory", "backstop"):
            builders.append(blend_proofs.candidates)
        if package in ("contracts", "factory"):
            builders.append(comet_proofs.candidates)
        if record.get("ai_review", {}).get("status") == "matched" and record.get("hypothesis"):
            builders.append(lambda s, t, r, e: reviewed_claims.models(r, e))
        if extended:
            from . import reviewed_extensions
            builders.append(lambda s, t, r, e: reviewed_extensions.candidates(
                s, t, r, e, diagnostics=diagnostics[t]))
        for build in builders:
            try:
                for candidate in build(scan, target, record, endpoint):
                    frozen = _freeze(target, endpoint, record, candidate)
                    folder = out / f"claim-{len(jobs)+1:03}"
                    folder.mkdir()
                    write_json(folder / "frozen.json", frozen)
                    jobs.append((target, folder, frozen, candidate))
            except ERRORS as error:
                diagnostics[target].append(str(error)[:600])
    return jobs


def _prove(library, job):
    from . import reviewed_replay
    target, folder, frozen, candidate = job
    try:
        name = candidate["name"]
        directory = folder / "lean"
        require(read(folder / "frozen.json") == frozen, "frozen proposition changed")
        check = reviewed_replay.check(library, directory, prelude=candidate["prelude"],
                                      statements={name: frozen["statement"]}, proofs={name: candidate["proof"]})
        require(read(folder / "frozen.json") == frozen, "frozen proposition changed during replay")
        receipt = dict(name=name, directory=str(directory), frozen=frozen, check=check)
        write_json(folder / "receipt.json", receipt)
        return target, receipt, None
    except ERRORS as error:
        return target, None, str(error)[:600]


def _compare_baseline(directory, report, plan_pin, receipts):
    old = read(directory / "reviewed.json")
    require(old["format"] == "srbl-reviewed-projections-v1" and
            old["sha256"] == fingerprint({k: v for k, v in old.items() if k != "sha256"}) and
            old["source_run"] == report["sha256"] and old["plan_sha256"] == plan_pin,
            "baseline does not match this run and plan")

    def identities(rows):
        result = set()
        for row in rows:
            check = row["check"]
            require(check["status"] == check["replay"] == "passed", "missing proof replay")
            name = row["name"]
            result.add((row["frozen"]["sha256"], name, check["statement_sha256"][name],
                        check["inputs_sha256"], fingerprint(check["dependencies"])))
        return result

    before, after = identities(old["receipts"]), identities(receipts)
    require(before and before <= after, "a prior frozen proof was lost or changed")
    return dict(sha256=old["sha256"], preserved=len(before), added=len(after - before))


def execute(args):
    from . import reviewed_coverage
    offline()
    run = args.evidence.resolve()
    out = new_run(args.out)
    report, config, scan, path, plan = _inventory(run, out, args.supplement)
    pin = digest(path)
    diagnostics = defaultdict(list)
    index = report["repository"]["endpoint_index"]
    extras = {}
    if args.extended:
        from . import reviewed_extensions
        specs = reviewed_extensions.specifications(scan, index, plan)
        write_json(out / "functional.json", specs)
        extras["functional"] = specs
    jobs = _prepare(scan, index, plan, out, diagnostics, extended=args.extended)
    receipts = []
    with ThreadPoolExecutor(max_workers=args.jobs) as executor:
        for target, receipt, error in executor.map(lambda job: _prove(config.soroban_lean, job), jobs):
            if error is not None:
                diagnostics[target].append(error)
            else:
                receipts.append(receipt)
    require(hybrid._receipt(run) == report and digest(path) == pin and
            hybrid._inputs(config, out) == report["inputs"], "changed proof inputs")
    coverage = reviewed_coverage.check(run, path, receipts, expected_count=len(index), diagnostics=diagnostics)
    if args.baseline:
        extras["baseline"] = _compare_baseline(args.baseline, report, pin, receipts)
    write_json(out / "coverage.json", coverage)
    # This command measures projection coverage. Intent and host correspondence
    # remain separate even if every projection is proved.
    complete = coverage["source_proved"] == len(index) and bool(index)
    result = dict(format="srbl-reviewed-projections-v1", status="covered" if complete else "incomplete",
                  exit_code=0 if complete else 3, source_run=report["sha256"], plan_sha256=pin,
                  coverage=coverage, attempts=len(jobs), receipts=receipts,
                  correspondence="open", intent="inferred", provider="offline", **extras)
    result["sha256"] = fingerprint(result)
    write_json(out / "reviewed.json", result)
    _markdown(out, result)
    return result


def _markdown(out, result):
    from .repository_report import _cell
    coverage = result["coverage"]
    lines = ["# Offline Lean projections", "",
             f"Source proofs cover {coverage['source_proved']} of {coverage['total']} endpoints. "
             f"{coverage['reviewed_source_proved']} cover a projection of a reviewed hypothesis. "
             f"The strongest result is conditional for {coverage['conditional_checked']} and "
             f"model-only for {coverage['model_checked']}. {coverage['open']} remain open.", "",
             f"Model checks cover {coverage['any_scope']['model']} endpoints in total. "
             f"{coverage['any_scope']['overlap']} endpoints have results in more than one category. "
             "Each endpoint contributes once to the strongest-result counts.", "",
             "Conditional proofs can assume opaque local helper results, conversion laws or a "
             "modified translation of diverging calls. Check the premises of the linked theorem "
             "before interpreting any of these results.", "",
             "A source proof covers the stated behavior of the extracted Lean definitions under "
             "the listed SDK assumptions. It does not certify the entire prose claim, business intent, "
             "the production host or the compiled Wasm. Review status concerns the proposal only.", "",
             "| Endpoint | Review | Strongest result | Claim and proof | Remaining limits |",
             "|---|---|---|---|---|"]
    directories = {r["frozen"]["sha256"]: Path(r["directory"]).parent.relative_to(out)
                   for r in result["receipts"]}
    for target, row in coverage["endpoints"].items():
        links = []
        for proof in row["proofs"]:
            directory = directories[proof["frozen_sha256"]]
            links.append(f"[{_cell(proof['name'])}]({directory}/receipt.json)")
        lines.append(f"| {_cell(target)} | {row['review']} | {row['status']} | "
                     f"{', '.join(links) or '—'} | {_cell(' '.join(row['reasons']))} |")
    if "baseline" in result:
        prior = result["baseline"]
        lines.extend(["", f"Replayed {prior['preserved']} prior proofs with unchanged propositions, "
                      f"proof inputs and dependencies. Added {prior['added']} proof receipts."])
    if "functional" in result:
        lines.extend(["", "## Independently checked functional specifications", "",
                      "These [typed proposals](functional.json) are separate from the original Claude "
                      "reviews and carry no proof or business intent credit.", "",
                      "| Endpoint | Source support |", "|---|---|"])
        for target, spec in sorted(result["functional"].items()):
            lines.append(f"| {_cell(target)} | {spec['review']['status']} |")
    for receipt in result["receipts"]:
        frozen = receipt["frozen"]
        folder = directories[frozen["sha256"]]
        lines.extend(["", f"## {_cell(frozen['target'])} · {frozen['scope']}", "",
                      f"{_cell(frozen['coverage'])} ({frozen['origin']})", "",
                      f"[Frozen proposition and citations]({folder}/frozen.json) · "
                      f"[Lean inputs]({folder}/lean/inputs.json) · [Replay log]({folder}/lean/replay/lean.log)", "",
                      *("- " + _cell(item) for item in frozen["assumptions"])])
    (out / "reviewed.md").write_text("\n".join(lines) + "\n")
