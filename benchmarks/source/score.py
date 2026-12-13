#!/usr/bin/env python3
"""Compare matched source cases. No execution of the benchmarked tools or external agents."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "cli"))
from srbl_core.evidence import fingerprint
from srbl_core.execution import CheckError, digest, require
from srbl_core.goals import STATUS
from srbl_core.lean import PROOF_FILE, compare_statements
from srbl_core.source_report import _verdict


def read(path):
    return json.loads(path.read_text())


def index(items, key="id"):
    result = {}
    for item in items:
        ident = item[key]
        require(ident not in result, f"duplicate {key} {ident}")
        result[ident] = item
    return result


def corpus(path):
    doc = read(path)
    require(doc["format"] == "srbl-source-corpus-v1" and doc["cases"], "expected a nonempty corpus")
    cases = index(doc["cases"])
    matched = index(doc["cases"], "lusterna_id")
    files = {k: path.parent / doc[k] for k in ("source", "spec", "lusterna_spec")}
    srbl = index(read(files["spec"])["properties"])
    lusterna = index(read(files["lusterna_spec"])["properties"])
    require(srbl.keys() == cases.keys() and lusterna.keys() == matched.keys(), "spec case IDs differ")
    for ident, case in cases.items():
        prop = lusterna[case["lusterna_id"]]
        require(prop["title"] == ident and prop["natspec"] == srbl[ident]["description"] == case["description"]
                and prop.get("locked", True) is True and srbl[ident].get("locked", True) is True
                and srbl[ident]["entrypoints"] == [case["package"] + "::" + case["endpoint"]]
                and all(srbl[ident][k] == v for k, v in case.get("rule", {}).items())
                and len(prop["kind"]["Rule"]["fns"]) == 1
                and prop["kind"]["Rule"]["fns"][0].split("::")[-1] == case["endpoint"]
                and case["expected"] in ("Proven", "Refuted"), f"unexpected subject or expectation for {ident}")
    return cases, {k: digest(v) for k, v in dict(files, manifest=path).items()}, lusterna


def check_replay(folder, item, verdict):
    """Cross-check the archived replay artifacts. Lean itself ran in the verifier."""
    replay = (folder / item["directory"] / "replay").resolve()
    require(replay.is_relative_to(folder.resolve()), "replay outside run directory")
    require(digest(replay / PROOF_FILE) == item["proof_sha256"], "replayed proof digest changed")
    if verdict == "Proven":
        models = {p.name: digest(p) for p in (replay / "EndpointScan").glob("*.lean")}
        require(models and models == item["model"], "replayed model changed")
        expected = {item["theorem"]: item["statement_sha256"]}
    else:
        witness = item["counterexample"]
        require(read(replay.parent / "types.json") == {item["theorem"]: item["statement_sha256"]},
                "refuted statement digest changed")
        expected = {witness["theorem"]: witness["negation_sha256"]}
    compare_statements(replay / "proof.log", list(expected), expected)


def srbl_run(path, cases, pins):
    data = read(path)
    code = data["exit_code"]
    require(data["format"] == "srbl-source-v1" and code in (0, 1, 3) and data["status"] == STATUS[code],
            "invalid, changed or failed source execution")
    require(data["spec_sha256"] == pins["spec"] and data["sources"]["src/lib.rs"] == pins["source"],
            "source or specification changed")
    body = {k: v for k, v in data.items() if k not in ("status", "exit_code", "directory", "sha256")}
    if code == 0:
        require(fingerprint(body) == data["sha256"], "source receipt mismatch")
    else:
        require("sha256" not in data, "unexpected success receipt for incomplete or refuted run")
    rows = {}
    for package, project in data["packages"].items():
        for endpoint, row in project["endpoints"].items():
            for item in row.get("properties", [row]):
                if item["status"] == "out_of_scope":
                    continue
                prop = item["property"]
                ident = prop["id"]
                require(ident in cases and ident not in rows, f"unexpected or duplicate case {ident}")
                case = cases[ident]
                require(project["source_sha256"] == pins["source"] and case["package"] == package
                        and case["endpoint"] == endpoint and item["origin"] == "supplied"
                        and prop["locked"] is True and prop["description"] == case["description"],
                        f"wrong source, claim or endpoint for {ident}")
                status = item["status"]
                verdict = _verdict(item, project, False)
                result = dict(verdict=verdict, status=status, evidence="unresolved",
                              assumptions=item.get("goal", {}).get("assumptions", []))
                if status in ("proved_under_assumptions", "checked_under_adapter", "refuted"):
                    try:
                        require(verdict in ("Proven", "Refuted") and status != "checked_under_adapter"
                                and not item.get("adapter"), "missing native replay or adapter-only result")
                        check_replay(path.parent, item, verdict)
                        result.update(evidence="recorded_replay", statement=item["statement_sha256"],
                                      proof=item["proof_sha256"])
                        if verdict == "Refuted":
                            result["witness"] = item["counterexample"]
                    except (CheckError, OSError, KeyError, ValueError) as error:
                        result.update(verdict="Invalid", evidence="invalid_credit", reason=str(error))
                rows[ident] = result
    return rows, dict(source_json=digest(path), receipt=data.get("sha256"),
                      evidence_sha256=fingerprint(body), exit_code=code, tools=data["tools"],
                      lock=data.get("lock_sha256"), assumptions=data["assumptions"])


# Lusterna report overview as emitted by src/stage/report/templates/overview.md.
ROW = re.compile(r"\| (\d+) \| \[([^\]]+)\]\(#property-\1\) \| rule \| ([^|]+) \| (\d+)/(\d+) \|")


def overview(text, props):
    require("# Lusterna Verification Report" in text and "### Overview" in text, "missing Lusterna overview")
    rows = {}
    for line in text.split("### Overview", 1)[1].splitlines():
        if line.startswith("###"):
            break
        if "(#property-" not in line:
            continue
        match = ROW.fullmatch(line.strip())
        require(match, "unsupported overview row")
        number, ident, status, good, total = match.groups()
        require(int(number) in props and props[int(number)]["title"] == ident and ident not in rows,
                f"unmatched Lusterna row {number}")
        require(status in ("Proven", r"Proven\*", "Open", "Unprovable", "Refuted", "Not run", "Skipped"),
                f"unknown Lusterna verdict {status}")
        good, total = int(good), int(total)
        require(good <= total and (not status.startswith("Proven") or good == total > 0)
                and (status != "Refuted" or good < total), "inconsistent Lusterna theorem count")
        rows[ident] = dict(verdict="Conditional" if status == r"Proven\*" else status,
                           evidence="report_only", proven_theorems=good, theorems=total)
    require(rows, "no supported Lusterna rule rows")
    return rows


def lusterna_run(root, props, pins):
    folder = root / "lusterna"
    require(digest(root / "src/lib.rs") == pins["source"], "different Lusterna Rust source")
    spec = read(folder / "lusterna.json")
    roots = ["crate::" + p["kind"]["Rule"]["fns"][0] for p in props.values()]
    require(index(spec["properties"]) == props and index(read(folder / "properties.json")) == props,
            "different Lusterna properties")
    require(spec["entrypoints"] == roots and spec.get("infer", False) is False and not spec.get("add_opaque"),
            "different Lusterna translation scope")
    report = folder / "report.md"
    return overview(report.read_text(), props), dict(
        report=digest(report), spec=digest(folder / "lusterna.json"), properties=digest(folder / "properties.json"))


def summarize(rows, cases):
    counts = Counter()
    for ident in cases:
        verdict = rows.get(ident, {}).get("verdict", "Missing")
        counts[verdict] += 1
    matches = sum(rows.get(i, {}).get("verdict") == case["expected"] for i, case in cases.items())
    contradictions = [i for i, r in rows.items() if r["verdict"] in ("Proven", "Conditional", "Refuted")
                      and ("Proven" if r["verdict"] == "Conditional" else r["verdict"]) != cases[i]["expected"]]
    executed = len(rows) - counts["Skipped"] - counts["Not run"]
    invalid = sorted(i for i, r in rows.items() if r["verdict"] == "Invalid")
    return dict(total=len(cases), observed=len(rows), missing=counts["Missing"], executed=executed,
                outcomes=dict(counts), expected_matches=matches, match_fraction=matches / len(cases) if executed else None,
                contradictions=sorted(contradictions), invalid_credits=invalid)


def score(manifest, srbl=None, repeat=None, lusterna=None):
    cases, pins, props = corpus(manifest)
    results, inputs = {"srbl": {}, "lusterna": {}}, {}
    require(not repeat or srbl, "--repeat requires --srbl")
    if srbl:
        results["srbl"], inputs["srbl"] = srbl_run(srbl, cases, pins)
    if lusterna:
        results["lusterna"], inputs["lusterna"] = lusterna_run(lusterna, props, pins)
    if repeat:
        require(not repeat.samefile(srbl), "repeat must be another run")
        results["repeat"], inputs["repeat"] = srbl_run(repeat, cases, pins)
        require(inputs["repeat"]["source_json"] != inputs["srbl"]["source_json"],
                "repeat must have distinct execution evidence")
    summary = {k: summarize(rows, cases) for k, rows in results.items()}
    categories = {}
    for category in sorted({c["category"] for c in cases.values()}):
        group = {i: c for i, c in cases.items() if c["category"] == category}
        categories[category] = {k: summarize({i: r for i, r in rows.items() if i in group}, group)
                                for k, rows in results.items()}
    paired = [i for i in cases if all(results[t].get(i, {}).get("verdict") not in
              (None, "Not run", "Skipped", "Invalid") for t in ("srbl", "lusterna"))]
    matches = sum(results["srbl"][i]["verdict"] == results["lusterna"][i]["verdict"] for i in paired)
    comparison = dict(paired=len(paired), matching_verdicts=matches,
                      scope="Lusterna report only. No independent proof replay or product parity established.")
    if repeat:
        first, second = inputs["srbl"]["receipt"], inputs["repeat"]["receipt"]
        comparison["receipt_match"] = None if first is None and second is None else first == second
        comparison["evidence_match"] = all(inputs["srbl"][k] == inputs["repeat"][k]
                                           for k in ("exit_code", "evidence_sha256"))
        comparison["changed_cases"] = [i for i in cases if results["srbl"].get(i) != results["repeat"].get(i)]
    rows = [dict(id=i, category=c["category"], expected=c["expected"],
                 **{k: values.get(i, dict(verdict="Missing")) for k, values in results.items()})
            for i, c in cases.items()]
    return dict(format="srbl-matched-score-v1", scorer_sha256=digest(Path(__file__)),
                corpus=pins, inputs=inputs, summary=summary,
                comparison=comparison, categories=categories, cases=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--corpus", type=Path, default=Path(__file__).parent / "corpus/manifest.json")
    parser.add_argument("--srbl", type=Path, help="source.json alongside the replay directory tree")
    parser.add_argument("--repeat", type=Path, help="a second source.json for a fresh run")
    parser.add_argument("--lusterna", type=Path, help="matching Cargo root containing lusterna/report.md")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    try:
        result = score(args.corpus, args.srbl, args.repeat, args.lusterna)
        with args.out.open("x") as stream:
            json.dump(result, stream, indent=2, sort_keys=True)
            stream.write("\n")
    except (CheckError, KeyError, OSError, TypeError, ValueError) as error:
        parser.error(str(error))
    print(json.dumps(result["summary"], sort_keys=True))
    return int(any(s["invalid_credits"] or s["contradictions"] for s in result["summary"].values())
               or result["comparison"].get("receipt_match") is False
               or result["comparison"].get("evidence_match") is False)


if __name__ == "__main__":
    sys.exit(main())
