"""Compare recorded proof subjects without reusing evidence or issuing verdicts."""
from collections import Counter

from .evidence import fingerprint
from .execution import require
from .source_report import _verdict


def _subjects(report):
    require(report.get("format") == "srbl-source-v1", "expected srbl-source-v1 evidence")
    context = {k: report.get(k) for k in ("tools", "dependencies_sha256", "lock_sha256", "assumptions")}
    result = {}
    for package, project in report["packages"].items():
        storage = "automatic" in project
        for name, row in project["endpoints"].items():
            items = row.get("properties", [row])
            keys = ("root", "model", "imported_models", "property", "invariant", "adapter",
                    "goal", "origin", "statement_sha256", "translation_review")
            obligations = sorted(fingerprint({k: item.get(k) for k in keys}) for item in items)
            subject = fingerprint([context, project.get("manifest_sha256"), project.get("receipt"),
                                   project.get("assumptions"), row.get("abi"), obligations])
            checked = bool(items and report.get("exit_code") != 4 and row.get("abi") and
                           all(_verdict(i, project, storage) == "Proven" and
                               (storage or (i.get("model") and i.get("imported_models"))) for i in items))
            result[f"{package}::{name}"] = dict(subject=subject, checked=checked, status=row["status"])
    return result


def compare(previous, current):
    before, after = _subjects(previous), _subjects(current)
    rows = {}
    for endpoint in sorted(before.keys() | after.keys()):
        old, new = before.get(endpoint), after.get(endpoint)
        if not old or not new:
            state = "added" if new else "removed"
        elif not new["checked"]:
            state = "stale" if old["checked"] else "unchecked"
        elif not old["checked"]:
            state = "newly_checked"
        else:
            state = "unchanged" if old["subject"] == new["subject"] else "changed"
        rows[endpoint] = dict(state=state, previous=old, current=new)
    return dict(format="srbl-comparison-v1", endpoints=rows,
                counts=dict(Counter(r["state"] for r in rows.values())))
