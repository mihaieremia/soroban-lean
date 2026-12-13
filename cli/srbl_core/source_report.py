"""Read-only presentation of checked source obligations, grouped by requested property."""
from collections import Counter
import html
import json
from pathlib import Path
import re
from urllib.parse import quote

from .execution import write_json


def _pin(value):
    return isinstance(value, str) and re.fullmatch("[a-f0-9]{64}", value)


def _verdict(item, project, storage):
    status = item.get("status")
    if status == "translation_blocked":
        return "Unprovable"
    if item.get("findings") or item.get("diagnostics"):
        return "Open"
    if storage:
        return ("Proven" if status == "checked_under_adapter" and project.get("replay") == "passed"
                and _pin(project.get("receipt")) and _pin(project.get("automatic", {}).get("proof_sha256"))
                else "Open")
    if (item.get("replay") != "passed" or not _pin(item.get("statement_sha256"))
            or not _pin(item.get("proof_sha256")) or not item.get("theorem")):
        return "Open"
    if status == "refuted" and _pin(item.get("counterexample", {}).get("negation_sha256")):
        return "Refuted"
    return "Proven" if status in ("proved_under_assumptions", "checked_under_adapter") else "Open"


def _obligation(package, method, project, item, storage):
    meta = item.get("property") or {}
    goal = item.get("goal") or {}
    adapter = item.get("adapter") or {}
    result = dict(endpoint=f"{package}::{method}", status=item.get("status", "open"),
                  origin=item.get("origin", "adapter" if storage else "unknown"),
                  scope="adapter" if storage or adapter or item.get("status") == "checked_under_adapter" else "native",
                  verdict=_verdict(item, project, storage),
                  assumptions=[*project.get("assumptions", []), *goal.get("assumptions", []),
                               *adapter.get("assumptions", [])],
                  diagnostics=[*item.get("findings", []), *item.get("diagnostics", [])])
    if storage:
        result.update(directory=f"stateful/{package}", receipt=project.get("receipt"),
                      statement=project.get("scope"), replay=project.get("replay"),
                      proof_sha256=project["automatic"].get("proof_sha256"))
    for field in ("theorem", "goal", "root", "file", "span", "directory", "counterexample", "statement_sha256",
                  "proof_sha256", "replay", "invariant", "translation_review"):
        if field in item:
            result[field] = item[field]
    for field in ("obligation", "invariant"):
        if field in meta:
            result[field] = meta[field]
    return result


def _complete(prop, changed):
    rows = prop["obligations"]
    diagnostics = prop["diagnostics"]
    actual = {r["endpoint"] for r in rows}
    missing = set(prop.get("selected", [])) - actual
    if missing:
        diagnostics.append("Missing obligations for " + ", ".join(sorted(missing)))
    if prop.get("kind") == "invariant":
        phases = set()
        expected = set()
        for row in rows:
            inv = row.get("invariant") or row.get("obligation")
            if not isinstance(inv, dict):
                continue
            prefix = row["endpoint"].split("::")[0] + "::"
            phases.add((row["endpoint"], inv.get("phase")))
            for key, phase in (("initializers", "initialization"), ("transitions", "preservation")):
                for method in inv.get(key, []):
                    expected.add((method if "::" in method else prefix + method, phase))
        if (not expected or phases != expected or len(phases) != len(rows)
                or {phase for _, phase in phases} != {"initialization", "preservation"}):
            diagnostics.append("Initialization or preservation coverage is incomplete.")
    results = {r["verdict"] for r in rows}
    if changed:
        diagnostics.append("Run inputs or the expected receipt changed.")
        for row in rows:
            row["verdict"] = "Open"
    if changed or not rows:
        verdict = "Open"
    elif "Refuted" in results:
        verdict = "Refuted"
    elif "Unprovable" in results:
        verdict = "Unprovable"
    elif results == {"Proven"} and not diagnostics:
        verdict = "Proven"
    else:
        verdict = "Open"
    prop.update(verdict=verdict, scope="adapter" if any(r["scope"] == "adapter" for r in rows) else "native",
                assumptions=list(dict.fromkeys(a for r in rows for a in r["assumptions"])))


def _storage_drafts(groups, package, project):
    """Keep distinct read-back and typed-slot theorems, even on overlapping endpoints."""
    covered = set()
    for draft in project.get("drafts", []):
        key = f"{package}::{draft['theorem']}"
        methods = draft["endpoints"]
        rows = []
        for method in methods:
            if method in project["endpoints"]:
                row = _obligation(package, method, project, project["endpoints"][method], True)
                row["theorem"] = draft["theorem"]
                row["assumptions"].extend(draft.get("assumptions", []))
                rows.append(row)
                covered.add(method)
        groups[key] = dict(id=key, kind="storage", description=draft["template"], locked=False,
                           selected=[f"{package}::{method}" for method in methods],
                           diagnostics=[], obligations=rows, draft=draft)
    return covered


def _summary(report):
    groups, excluded, inventory = {}, [], []
    spec = report.get("spec") or {}
    for prop in spec.get("properties", []):
        groups[prop["id"]] = dict(prop, obligations=[], diagnostics=[])
    for package, project in report["packages"].items():
        host = project.get("host") or {}
        inventory.append(dict(package=package, status=project["inventory"], endpoints=len(project["endpoints"]),
                              host={k: host[k] for k in ("protocol", "coverage", "correspondence") if k in host},
                              blockers=project.get("blockers", []), diagnostics=project.get("diagnostics", [])))
        storage = "automatic" in project
        covered = _storage_drafts(groups, package, project) if storage else set()
        for method, row in project["endpoints"].items():
            if method in covered:
                continue
            if row.get("status") == "out_of_scope":
                excluded.append(f"{package}::{method}")
                continue
            for index, item in enumerate(row.get("properties", [row]), 1):
                meta = item.get("property") or {}
                goal = item.get("goal") or {}
                key = meta.get("id") or item.get("id")
                if not key:
                    key = f"{package}::storage-adapter" if storage else f"{package}::{method}#{index}"
                    while not storage and key in groups:
                        key += "#"
                prop = groups.setdefault(key, dict(id=key, kind=meta.get("kind", "storage" if storage else "rule"),
                    description=meta.get("description") or goal.get("source") or project.get("scope"),
                    locked=meta.get("locked", False), diagnostics=[], obligations=[]))
                prop["obligations"].append(_obligation(package, method, project, item, storage))
    properties = list(groups.values())
    for prop in properties:
        _complete(prop, report.get("exit_code") == 4 or report.get("status") == "changed")
    proven = Counter(p["scope"] for p in properties if p["verdict"] == "Proven")
    counts = Counter(p["verdict"] for p in properties)
    coverage = dict(properties=len(properties), obligations=sum(len(p["obligations"]) for p in properties),
                    verdicts={v: counts[v] for v in ("Proven", "Refuted", "Unprovable", "Open")},
                    proven_native=proven["native"], proven_under_adapter=proven["adapter"],
                    excluded=len(excluded), endpoints=report.get("coverage", {}))
    return dict(format="srbl-source-report-v1", status=report["status"], exit_code=report["exit_code"],
                source="source.json", receipt=report.get("sha256"), coverage=coverage, properties=properties,
                excluded=excluded, inventory=inventory, diagnostics=report.get("diagnostics", []),
                assumptions=report.get("assumptions", []), intent=report.get("intent", "unconfirmed"),
                correspondence=report.get("correspondence", "open"))


def _text(value):
    """Keep arbitrary descriptions and diagnostic text inside one Markdown cell."""
    value = " ".join(str(value).split())
    return re.sub(r"([\\`*_\[\]|~])", r"\\\1", html.escape(value, quote=False))


def _link(out, path):
    if path and (out / path).resolve().is_relative_to(out.resolve()) and (out / path).is_dir():
        return f"[files]({quote(path)}/)"
    return "[inventory](scan/report.json)" if (out / "scan/report.json").exists() else "—"


def render(out: Path, report: dict):
    """Write derived reports without modifying the source evidence or signing a new receipt."""
    summary = _summary(report)
    c = summary["coverage"]
    lines = ["# Source verification", "", f"Run **{_text(summary['status'])}** · "
             f"Properties **{c['properties']}** · Obligations **{c['obligations']}** · Excluded methods **{c['excluded']}**", "",
             " | ".join(f"**{n}** {v}" for v, n in c["verdicts"].items()), "",
             f"Proven under native assumptions **{c['proven_native']}** · Proven under adapters **{c['proven_under_adapter']}**",
             "", "Business intent and production correspondence remain open. "
             "Unprovable indicates blocked translation. Open indicates incomplete evidence.",
             "", "[Property report](report.json) · [Source evidence](source.json)", ""]
    if summary["receipt"]:
        lines += [f"Receipt `{summary['receipt']}`", ""]
    for message in summary["diagnostics"] + summary["assumptions"]:
        lines.append("- " + _text(message))
    lines += ["", "## Workspace", "", "| Package | Inventory | Methods | Host model references / imports |",
              "|---|---|---|---|"]
    for row in summary["inventory"]:
        host = row["host"].get("coverage", {})
        refs = f"{host['model_references']} / {host['imports']}" if "model_references" in host and "imports" in host else "—"
        lines.append(f"| {_text(row['package'])} | {_text(row['status'])} | {row['endpoints']} | {refs} |")
    if any(row["host"] for row in summary["inventory"]):
        lines += ["", "A host model reference identifies a Lean model. Host equivalence requires separate evidence."]
    for row in summary["inventory"]:
        for message in row["diagnostics"] + row["blockers"]:
            lines += ["", f"**{_text(row['package'])}** {_text(message)}"]
    if summary["excluded"]:
        lines += ["", "Excluded methods include " + ", ".join(map(_text, summary["excluded"])) + "."]
    for prop in summary["properties"]:
        lines += ["", f"## {_text(prop['id'])} · {prop['verdict']} ({prop['scope']})", ""]
        if prop.get("description"):
            lines += [_text(prop["description"]), ""]
        lines += ["| Method | Source | Origin | Phase | Verdict | Status | Evidence |", "|---|---|---|---|---|---|---|"]
        details = []
        for row in prop["obligations"]:
            endpoint = _text(row["endpoint"])
            phase = (row.get("invariant") or {}).get("phase", "—")
            source = row.get("file", "—")
            span = row.get("span")
            if isinstance(span, dict) and isinstance(span.get("beg"), dict) and "line" in span["beg"]:
                source = f"{source}:{span['beg']['line']}"
            lines.append(f"| {endpoint} | {_text(source)} | {_text(row['origin'])} | {_text(phase)} | "
                         f"{row['verdict']} | {_text(row['status'])} | "
                         f"{_link(out, row.get('directory'))} |")
            claim = (row.get("goal") or {}).get("statement")
            if claim:
                details.append(f"**{endpoint}** {_text(claim)}")
            if row.get("counterexample"):
                details.append("Counterexample " + _text(json.dumps(row["counterexample"], ensure_ascii=False)))
            details.extend(f"**{endpoint}** {_text(message)}" for message in row["diagnostics"])
        for message in details + list(map(_text, prop["diagnostics"])):
            lines += ["", message]
        if prop["assumptions"]:
            lines += ["", "**Additional assumptions**", "", *["- " + _text(a) for a in prop["assumptions"]]]
    write_json(out / "report.json", summary)
    (out / "README.md").write_text("\n".join(lines) + "\n")
