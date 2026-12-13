"""Combine separately collected archives on the full frozen denominator."""
import argparse
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from benchmarks.qualification import prepare, score
from srbl_core.execution import require
from srbl_core.evidence import fingerprint


def open_cases(records):
    """Partition open rows by first unmet check, without changing credit."""
    groups = {}
    for record in records:
        for key, row in record["cases"].items():
            if row["verdict"] != "Open":
                continue
            if record["mode"] == "lusterna":
                reason = "external_open"
            elif not row.get("drafted"):
                reason = "no_predicate"
            elif row.get("canonical_match") is None:
                reason = "no_oracle"
            elif not row["canonical_match"]:
                reason = "predicate_differs"
            elif row.get("intent") not in ("matched", "locked"):
                reason = "intent_open"
            elif row.get("scope") == "adapter":
                reason = "adapter"
            else:
                reason = "proof_open"
            groups.setdefault(reason, {}).setdefault(key, []).append(record["trial"])
    return groups


def compare(archives, trials=3):
    """Missing archives and missing projects stay visible in every eligible configuration."""
    manifest = prepare.manifest()
    configs, runs, providers, checks = [], {}, {}, []
    for path in archives:
        result = score.score(path)
        config = result["config"]
        configs.append(dict(archive=str(path), config=config, evidence_sha256=fingerprint(result)))
        checks.extend(result["incremental"])
        require(config["trials"] <= trials, "increase --trials to include every observed repetition")
        for record in result["records"]:
            key = record["project"], record["mode"], record["trial"]
            require(key not in runs, f"overlapping trial {key}")
            runs[key] = record
            if record["mode"] in ("assisted", "hybrid"):
                origin = config["provider"]
                require(providers.setdefault(record["mode"], origin) == origin,
                        "cannot mix recorded fixtures with live observations")
    summary, gain = {}, {}
    for scope in ("matched", "platform"):
        projects = [p for p in manifest["projects"] if p["scope"] == scope]
        cases = {c["id"]: c for p in projects for c in p["cases"]}
        summary[scope] = {}
        for mode in score.MODES:
            if scope == "platform" and mode == "lusterna":
                continue
            records = []
            for project in projects:
                for number in range(1, trials + 1):
                    key = project["id"], mode, number
                    records.append(runs.get(key, dict(mode=mode, diagnostic="Missing trial", cases={
                        c["id"]: dict(verdict="Missing") for c in project["cases"]})))
            summary[scope][mode] = score.summarize(records, cases)
            summary[scope][mode]["open_cases"] = open_cases(records)
        baseline, hybrid = summary[scope]["offline"], summary[scope]["hybrid"]
        problems = []
        if providers.get("hybrid") != "claude":
            problems.append("Live hybrid trials unavailable")
        if trials < 3:
            problems.append("Fewer than three fresh trials")
        if any(s["missing"] or s["failed_invocations"] or s["changed"] or s["invalid"] or s["contradictions"]
               for s in (baseline, hybrid)):
            problems.append("Incomplete, contradictory or inconsistent evidence")
        if any(r["scope"] == scope and r["mode"] in ("hybrid", "offline") and not r["complete"]
               for r in checks):
            problems.append("Incremental comparison failed")
        old, new = set(baseline["stable_credit"]), set(hybrid["stable_credit"])
        gain[scope] = dict(blockers=problems, additions=sorted(new - old) if not problems else None,
                           losses=sorted(old - new) if not problems else None)
    return dict(format="srbl-qualification-comparison-v1", trials=trials, corpus=fingerprint(manifest),
                archives=configs, providers=providers, incremental=checks, summary=summary, hybrid_delta=gain)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archives", type=Path, nargs="+")
    parser.add_argument("--trials", type=int, default=3)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    try:
        report = compare([a.resolve() for a in args.archives], args.trials)
        score.save(args.out, report)
    except score.ERRORS as exc:
        parser.error(str(exc))
    print(json.dumps(report["hybrid_delta"], sort_keys=True))
    sys.exit(score.exit_code(report))
