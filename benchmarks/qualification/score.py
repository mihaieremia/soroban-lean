"""Rescore local qualification artifacts without starting Lean or an AI provider."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from benchmarks.qualification import prepare
from benchmarks.source import score as source
from srbl_core.evidence import fingerprint
from srbl_core.execution import CheckError, digest, require
from srbl_core.goals import unique_object
from srbl_core.source_report import _verdict

MODES = ("offline", "assisted", "hybrid", "lusterna")
ERRORS = (CheckError, KeyError, TypeError, ValueError, OSError, AttributeError)


def read(path):
    return json.loads(path.read_text(), object_pairs_hook=unique_object)


def save(path, data):
    with path.open("x") as stream:
        json.dump(data, stream, indent=2, sort_keys=True)
        stream.write("\n")


def inputs(workspace):
    """Pin all fixture files, excluding only the shared Cargo compilation cache."""
    result = {}
    for parent, directories, files in os.walk(workspace):
        if "target" in directories:
            directories.remove("target")
        for file in files:
            path = Path(parent) / file
            result[str(path.relative_to(workspace))] = digest(path)
    return result


def checked_source(folder, row, case, pins):
    """Credit only claims bound to a source report and its archived proof replay."""
    report = (folder / row["source_report"]).resolve()
    require(report.is_relative_to(folder.resolve()), "source report outside trial")
    data = read(report)
    require(Path(data["directory"]).resolve() == report.parent, "source evidence belongs to another trial")
    require(data["format"] == "srbl-source-v1" and data["exit_code"] in (0, 1, 3),
            "unsuccessful source run")
    package = data["packages"][case["package"]]
    require(package["source_sha256"] == pins[case["source"]] and
            data["lock_sha256"] == pins["contract/Cargo.lock"], "source or lock changed")
    for key, pin in pins.items():
        if key.startswith("contract/") and key.endswith((".rs", "Cargo.toml")):
            require(data["sources"][key.removeprefix("contract/")] == pin, "workspace changed")
    if data["exit_code"] == 0:
        body = {k: v for k, v in data.items() if k not in ("status", "exit_code", "directory", "sha256")}
        require(fingerprint(body) == data["sha256"], "source receipt changed")
    method = package["endpoints"][case["endpoint"]]
    item, = [v for v in method.get("properties", [method]) if v["property"]["id"] == case["id"]]
    require(item["property"]["locked"] is True and item["property"]["description"] == case["description"],
            "source property drift")
    verdict = {"proved": "Proven", "refuted": "Refuted"}[row["status"]]
    require(_verdict(item, package, False) == verdict and row["replay"] == "passed" and
            row["proof_sha256"] == item["proof_sha256"] and row["statement_sha256"] == item["statement_sha256"]
            and re.fullmatch("[0-9a-f]{64}", row["dependencies_sha256"]), "missing or changed proof evidence")
    source.check_replay(report.parent, item, verdict)
    if verdict == "Refuted":
        # Negative source rows contain the statement and negation but no
        # model map. Require the exact generated modules on both rebuilds.
        base = report.parent / item["directory"]
        original, replay = [{p.name: digest(p) for p in (base / name / "EndpointScan").glob("*.lean")}
                            for name in ("lean", "replay")]
        require(original and original == replay, "refutation model changed")
    adapter = item.get("adapter", {})
    require(adapter or item.get("translation_review", {}).get("status") == "matched", "translation not reviewed")
    assumptions = [*data["assumptions"], *item.get("goal", {}).get("assumptions", []),
                   *adapter.get("assumptions", [])]
    return dict(observed=verdict, replay="passed", statement=row["statement_sha256"],
                proof=row["proof_sha256"], dependencies=row["dependencies_sha256"],
                assumptions=assumptions, scope="adapter" if adapter else "source",
                source_report=row["source_report"], source_sha256=digest(report))


# The multi-crate control uses these four literal requirements. Keep this
# answer key independent of the verifier's evolving prose parser.
MULTI_CRATE = {"Return the smaller input.": "min", "Return the larger input.": "max",
               "On representable inputs, return the product.": "mul",
               "On representable inputs, return the sum.": "add"}


def predicate_target(case):
    if case.get("rule") is not None:
        return case["rule"]
    if case["source"].count("/") > 2 and case["description"] in MULTI_CRATE:
        return {"operation": MULTI_CRATE[case["description"]]}
    return None


def disposition(folder, row, case, pins):
    """Separate language alignment, proof evidence and checked benchmark credit."""
    require(row["entrypoints"] == [case["package"] + "::" + case["endpoint"]], "different endpoint")
    require(row["locked"] is True and row["description"] == case["description"], "changed locked requirement")
    canonical = predicate_target(case)
    predicate = row.get("predicate")
    agreement = None if canonical is None else fingerprint(predicate) == fingerprint(canonical)
    result = dict(verdict="Open", status=row["status"], intent=row.get("intent"),
                  drafted=bool(predicate), canonical_match=agreement)
    require(row["status"] in ("proved", "refuted", "open"), "unknown outcome")
    if row["status"] not in ("proved", "refuted"):
        return result
    result.update(checked_source(folder, row, case, pins))
    if row.get("intent") not in ("locked", "matched") or agreement is not True:
        result["reason"] = "unconfirmed intent or predicate differs from frozen rule"
    elif result["scope"] != "source":
        result["reason"] = "requires adapter assumptions"
    else:
        result["verdict"] = result["observed"]
    return result


def srbl(folder, project, pins, meta):
    path = folder / "hybrid.json"
    require(digest(path) == meta["report_sha256"], "hybrid report changed")
    from srbl_core.hybrid import _receipt
    data = _receipt(folder.resolve())
    require(data["format"] == "srbl-hybrid-v1" and data["mode"] == meta["mode"] and
            data["spec_sha256"] == pins["spec.json"], "hybrid input or mode mismatch")
    require(data["require_coverage"] is True, "coverage drift")
    require(meta["exit_code"] in (0, 1, 3) and meta["exit_code"] == data["exit_code"], "unexpected exit code")
    provider = data["provider"]
    require(meta["provider"] in (("offline",) if meta["mode"] == "offline" else ("claude", "recorded")),
            "unexpected provider for mode")
    require(provider["provider"] == meta["provider"] and provider["requests"] == len(provider["events"]),
            "provider mismatch")
    if meta["mode"] != "offline":
        require(data["independent_judge"] is True, "missing independent review")
    if meta["mode"] == "offline":
        require(not provider["requests"], "offline mode contacted a provider")
    known = source.index(project["cases"])
    rows = {}
    for key, row in source.index(data["obligations"]).items():
        if key not in known:
            continue  # Extra inferred claims never increase the matched denominator.
        try:
            if meta["mode"] != "offline" and row.get("intent") != "open":
                require(row["intent"] == "matched" and row["review"]["status"] == "matched",
                        "missing matched review")
            rows[key] = disposition(folder, row, known[key], pins)
        except ERRORS as error:
            rows[key] = dict(verdict="Invalid", reason=str(error))
    metrics = {k: provider[k] for k in ("requests", "limits", "elapsed", "sha256")}
    metrics["estimated_usd"] = provider.get("estimated_usd")
    metrics["outcomes"] = dict(Counter(e["status"] for e in provider["events"]))
    return rows, metrics


def trial(out, project, mode, number, pins, *, incremental=False, inputs_match=True):
    relative = Path(project["id"]) / mode / ("incremental" if incremental else str(number))
    folder = out / relative
    result = dict(project=project["id"], scope=project["scope"], trial=number, mode=mode,
                  directory=str(relative), cases={c["id"]: dict(verdict="Missing") for c in project["cases"]})
    if not (folder / "trial.json").exists():
        result.update(diagnostic="No execution record")
        return result
    try:
        require(inputs_match, "prepared fixture changed")
        meta = read(folder / "trial.json")
        require(all(meta[k] == result[k] for k in ("project", "mode", "trial")), "trial identity mismatch")
        result["run"] = meta
        if meta.get("diagnostic"):
            result["diagnostic"] = meta["diagnostic"]
            return result
        require(meta["inputs"] == fingerprint(pins), "changed trial inputs")
        if mode == "lusterna":
            spec = out / "inputs" / project["id"] / "lusterna.json"
            require(digest(spec) == pins["lusterna.json"], "Lusterna spec changed")
            rows, artifacts = source.lusterna_run(folder / "report", source.index(read(spec)["properties"]),
                                                  {"source": pins["contract/src/lib.rs"]})
            require(fingerprint(artifacts) == meta["report_sha256"], "external report changed")
        else:
            rows, result["usage"] = srbl(folder / "proofs", project, pins, meta)
        result["cases"].update(rows)
    except ERRORS as error:
        result["diagnostic"] = str(error)
        result["cases"] = {key: dict(verdict="Invalid") for key in result["cases"]}
    return result


def summarize(records, cases):
    totals = Counter()
    evidence = {k: [] for k in cases}
    for record in records:
        for key, row in record["cases"].items():
            verdict = row["verdict"]
            expected = cases[key]["expected"]
            totals[verdict] += 1
            if row.get("replay") == "passed":
                totals["replayed"] += 1
            if row.get("drafted"):
                totals["drafted"] += 1
            if row.get("scope") == "adapter":
                totals["adapter"] += 1
            if row.get("canonical_match") is True:
                totals["aligned"] += 1
            if verdict == expected:
                totals["matches"] += 1
            if expected == "Refuted":
                totals["false_targets"] += 1
                totals["false_proofs"] += int(verdict in ("Proven", "Conditional"))
            observed = row.get("observed", verdict)
            if observed in ("Proven", "Refuted", "Conditional") and (
                    "Proven" if observed == "Conditional" else observed) != expected:
                totals["contradictions"] += 1
            evidence[key].append({k: row.get(k) for k in
                                  ("verdict", "statement", "proof", "dependencies", "assumptions", "scope", "intent",
                                   "canonical_match", "status")})
    external = records[0]["mode"] == "lusterna"
    changed = [key for key, runs in evidence.items()
               if len({fingerprint(v) for v in runs if v["verdict"] != "Missing"}) > 1]
    stable = [key for key, runs in evidence.items() if len(runs) >= 3 and key not in changed and
              all(v["verdict"] == cases[key]["expected"] for v in runs)]
    attempts = sum(map(len, evidence.values()))
    usage = [row["usage"] for row in records if "usage" in row]
    estimates = [r["estimated_usd"] for r in usage]
    outcomes = dict(Counter(v["verdict"] for runs in evidence.values() for v in runs))
    return dict(unique_cases=len(cases), observations=attempts, outcomes=outcomes,
                expected_matches=totals["matches"], contradictions=totals["contradictions"],
                expected_refutations=totals["false_targets"], false_proofs=totals["false_proofs"],
                invalid=totals["Invalid"], replayed=totals["replayed"], adapter=totals["adapter"],
                drafted=totals["drafted"],
                exact_predicates=totals["aligned"], predicate_targets=sum(len(evidence[k]) for k, c in cases.items()
                                                                           if predicate_target(c) is not None),
                report_only=external, changed=sorted(changed),
                stable_credit=[] if external else sorted(stable),
                missing=totals["Missing"], failed_invocations=sum("diagnostic" in r for r in records),
                elapsed_seconds=sum(r["run"]["seconds"] for r in records if r.get("run", {}).get("command"))
                if not external and any(r.get("run", {}).get("command") for r in records) else None,
                usage_records=len(usage), requests=sum(v["requests"] for v in usage) if usage else None,
                provider_seconds=sum(v["elapsed"] for v in usage) if usage else None,
                estimated_usd=sum(estimates) if estimates and None not in estimates else None)


def score(out):
    manifest = prepare.manifest()
    config = read(out / "config.json")
    require(config["corpus"] == fingerprint(manifest), "corpus changed")
    require(set(config["modes"]) <= set(MODES) and config["modes"] and config["trials"] > 0 and
            len(config["modes"]) == len(set(config["modes"])) and config["projects"] and
            len(config["projects"]) == len(set(config["projects"])),
            "unknown configuration")
    projects = source.index(manifest["projects"])
    records, summary, incremental = [], {}, []
    for name in config["projects"]:
        project = projects[name]
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp) / name
            prepare.materialize(directory, project)
            pins = inputs(directory)
        inputs_match = inputs(out / "inputs" / name) == pins
        for mode in config["modes"]:
            if mode == "lusterna" and project["scope"] != "matched":
                continue
            fresh = [trial(out, project, mode, number, pins, inputs_match=inputs_match)
                     for number in range(1, config["trials"] + 1)]
            records.extend(fresh)
            if config["incremental"] and mode != "lusterna":
                warm = trial(out, project, mode, 1, pins, incremental=True, inputs_match=inputs_match)
                first = fresh[0]["cases"]
                warm["changed"] = [key for key, row in warm["cases"].items()
                                   if "Missing" not in (first[key]["verdict"], row["verdict"])
                                   and any(first[key].get(k) != row.get(k) for k in
                                          ("verdict", "status", "statement", "proof", "dependencies", "assumptions",
                                           "intent", "canonical_match", "scope"))]
                warm["complete"] = not warm["changed"] and not any(
                    r["verdict"] in ("Invalid", "Missing") for r in warm["cases"].values())
                incremental.append(warm)
    for scope in ("matched", "platform"):
        cases = {c["id"]: c for p in config["projects"] if projects[p]["scope"] == scope
                 for c in projects[p]["cases"]}
        for mode in config["modes"]:
            runs = [r for r in records if r["scope"] == scope and r["mode"] == mode]
            if runs:
                summary.setdefault(scope, {})[mode] = summarize(runs, cases)
    return dict(format="srbl-qualification-score-v1", config=config, scorer_sha256=digest(Path(__file__)),
                summary=summary, records=records, incremental=incremental)


def exit_code(report):
    rows = [row for scope in report["summary"].values() for row in scope.values()]
    incremental = report.get("incremental", [])
    if any(r["invalid"] or r["contradictions"] or r["changed"] for r in rows) or any(
            r["changed"] or any(c["verdict"] == "Invalid" for c in r["cases"].values()) for r in incremental):
        return 1
    if not rows or any(not r["complete"] for r in incremental) or any(
            r["expected_matches"] != r["observations"] for r in rows):
        return 3
    return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    try:
        result = score(args.archive.resolve())
        save(args.out, result)
    except ERRORS as exc:
        parser.error(str(exc))
    print(json.dumps(result["summary"], sort_keys=True))
    sys.exit(exit_code(result))
