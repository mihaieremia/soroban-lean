"""Reproducible repository views of hybrid evidence. No proof credit is granted here."""
from collections import Counter
import html
import re
from xml.etree import ElementTree as ET

from .execution import write_json

FORMAT = "srbl-repository-report-v1"


def _disposition(row, judge):
    status = row["status"]
    if status in ("refuted", "refuted_under_model"):
        return "refuted"
    if not row["entrypoints"]:
        return "endpoint_unresolved"
    if row.get("hypothesis"):
        return "advisory_hypothesis"
    if not row.get("predicate"):
        return "predicate_missing"
    if row["intent"] == "open" or (judge and row["intent"] != "matched"):
        return "intent_open"
    if status not in ("proved", "checked_under_model"):
        return "proof_open"
    if row.get("replay") != "passed":
        return "replay_missing"
    return status


def _entry(row, judge):
    issues = [*row.get("diagnostics", []), *row.get("review", {}).get("issues", [])]
    assumptions = list(row.get("assumptions", []))
    for check in row.get("checks", []):
        issues.extend(check.get("diagnostics", []))
        assumptions.extend(a for a in check.get("assumptions", []) if a not in assumptions)
    result = {k: row[k] for k in ("id", "entrypoints", "source", "intent", "status", "replay",
              "citation", "correspondence", "description", "kind", "model_report",
              "source_report", "sha256", "dependencies_sha256", "ai_review", "hypothesis") if k in row}
    result["disposition"] = _disposition(row, judge)
    result["diagnostics"] = issues
    result["assumptions"] = assumptions
    return result


def summary(report):
    """Keep protocol suggestions separate from the obligations controlling the exit code."""
    repository = report["repository"]
    goals = [_entry(row, report["independent_judge"]) for row in report["obligations"]]
    advice = [_entry(row, False) for row in repository["inferences"]]
    inventory = sorted(repository["inventory"])
    covered = {target for goal in goals for target in goal["entrypoints"]}
    scope = {k: repository[k] for k in ("packages", "excluded_packages", "storage_inference") if k in repository}
    if "endpoint_index" in repository:
        index = repository["endpoint_index"]
        counts = Counter(t for r in advice for t in r["entrypoints"])
        scope["endpoints"] = {name: dict(
            file=r["source"].get("file"), line=r["source"].get("line"), source=r["source"]["status"],
            evidence=r["source"].get("evidence"), translation=r["translation"],
            conditional=[k for k in ("codec_translation", "boundary_translation") if k in r],
            closure=r["closure"]["status"], helpers=len(r["closure"]["helpers"]),
            observations=counts[name], diagnostics=r["source"].get("diagnostics", []))
            for name, r in sorted(index.items())}
    return dict(**scope, format=FORMAT, status=report["status"], exit_code=report["exit_code"],
                mode=report["mode"], inventory=inventory, require_coverage=report["require_coverage"],
                uncovered=sorted(set(inventory) - covered), requirements=goals, advisory=advice,
                counts=dict(Counter(goal["disposition"] for goal in goals)),
                assumptions=report["assumptions"], diagnostics=report["diagnostics"])


def _cell(value):
    return html.escape(" ".join(str(value).split())).replace("|", "&#124;")


def _markdown(data):
    lines = ["# Repository verification", "",
             f"**{data['status']}** · Exit {data['exit_code']} · Endpoints {len(data['inventory'])} · "
             f"Requirements {len(data['requirements'])}", "",
             "Proof status concerns the stated model. Inferred rules describe code behavior. "
             "Production host and compiled execution correspondence remain open.", ""]
    if "packages" in data:
        lines.extend(["Selected packages — " + _cell(", ".join(data["packages"])),
                      "", "Excluded contract packages — " + _cell(", ".join(data["excluded_packages"]) or "none"), ""])
    if "endpoints" in data:
        lines.extend(["## Endpoint coverage", "",
                      "Helper counts include cited static Rust definitions. A conditional translation "
                      "abstracts dependencies and grants no proof credit. See the endpoint index in "
                      "[full evidence](hybrid.json) for assumptions and unresolved calls.", "",
                      "| Endpoint | Source | Translation | Conditional | Helpers | Closure | Observations |",
                      "|---|---|---|---|---:|---|---:|"])
        for name, item in data["endpoints"].items():
            location = item["file"] or "unresolved"
            if item["line"]:
                location += "#L" + str(item["line"])
            conditional = ", ".join(k.removesuffix("_translation") for k in item["conditional"]) or "—"
            cells = (name, location + " (" + item["source"] + ")", item["translation"], conditional,
                     item["helpers"], item["closure"], item["observations"])
            lines.append("| " + " | ".join(map(_cell, cells)) + " |")
        lines.append("")
    if data.get("storage_inference"):
        lines.extend(["## Storage inference coverage", "",
                      "This pass proposes direct storage postconditions. A draft grants no proof credit. "
                      "Zero drafts leave this pass without a storage claim for the method.", "",
                      "| Endpoint | ABI outputs | Inference | Drafts | Details |",
                      "|---|---|---|---:|---|"])
        for name, row in sorted(data["storage_inference"].items()):
            cells = (name, row["outputs"], row["status"], row["drafts"], " ".join(row.get("diagnostics", [])))
            lines.append("| " + " | ".join(map(_cell, cells)) + " |")
        lines.append("")
    for title, key in (("Requirements", "requirements"), ("Advisory protocol inferences", "advisory")):
        lines.extend([f"## {title}", ""])
        if key == "advisory":
            lines.extend(["These suggestions do not count toward requirement coverage or affect the exit code.", ""])
        if not data[key]:
            lines.extend(["None.", ""])
            continue
        lines.extend(["| ID | Endpoint | Origin | Intent | Proof | Replay | Disposition |",
                      "|---|---|---|---|---|---|---|"])
        for row in data[key]:
            fields = (row["id"], ", ".join(row["entrypoints"]), row["source"], row["intent"],
                      row["status"], row.get("replay") or "pending", row["disposition"])
            lines.append("| " + " | ".join(map(_cell, fields)) + " |")
        lines.append("")
        for row in data[key]:
            details = [row.get("description"), row.get("citation"), *row.get("assumptions", []),
                       *row["diagnostics"]]
            if any(details):
                lines.append(f"- **{_cell(row['id'])}** " + " · ".join(_cell(d) for d in details if d))
        lines.append("")
    for title, key in (("Endpoints without requirements", "uncovered"), ("Assumptions", "assumptions"),
                       ("Run diagnostics", "diagnostics")):
        if data[key]:
            lines.extend([f"## {title}", "", *["- " + _cell(d) for d in data[key]], ""])
    lines.extend(["[Machine report](repository.json) · [Full evidence](hybrid.json) · [CI results](junit.xml)", ""])
    return "\n".join(lines)


def _xml(value):
    # XML 1.0 disallows most control characters even in escaped content.
    return re.sub(r"[^\t\n\r\x20-\ud7ff\ue000-\ufffd\U00010000-\U0010ffff]", "?", str(value))


def _junit(data):
    suite = ET.Element("testsuite", name="srbl.repository")

    def testcase(group, name, outcome, message, diagnostics):
        case = ET.SubElement(suite, "testcase", classname="srbl." + group, name=_xml(name))
        if outcome:
            child = ET.SubElement(case, outcome, message=_xml(message))
            child.text = _xml("\n".join(map(str, diagnostics)))

    for row in data["requirements"]:
        disposition = row["disposition"]
        outcome = None if disposition in ("proved", "checked_under_model") else "failure"
        testcase("requirements", row["id"], outcome, disposition, row["diagnostics"])
    for row in data["advisory"]:
        testcase("advisory", row["id"], "skipped", row["disposition"], row["diagnostics"])
    for endpoint in data["uncovered"]:
        testcase("coverage", endpoint, "failure" if data["require_coverage"] else "skipped",
                 "uncovered", [])
    # A global translation, input or tool error can escape the individual rows.
    if data["exit_code"] and not suite.findall("testcase/failure"):
        testcase("run", "repository", "failure", data["status"], data["diagnostics"])
    suite.set("tests", str(len(suite)))
    suite.set("failures", str(len(suite.findall("testcase/failure"))))
    suite.set("skipped", str(len(suite.findall("testcase/skipped"))))
    return ET.ElementTree(suite)


def render(out, report):
    data = summary(report)
    paths = out / "repository.json", out / "repository.md", out / "junit.xml"
    write_json(paths[0], data)
    paths[1].write_text(_markdown(data), encoding="utf-8")
    _junit(data).write(paths[2], encoding="utf-8", xml_declaration=True)
    return paths
