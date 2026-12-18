"""Reproducible repository views of hybrid evidence. No proof credit is granted here."""
from collections import Counter
import html
import re
from xml.etree import ElementTree as ET

from .execution import write_json

FORMAT = "srbl-repository-report-v1"

# Model-checked dispositions. A bridged draft is also checked against the Aeneas extraction.
CHECKED = ("checked_under_model", "bridged_to_extraction")


def _disposition(row, judge):
    status = row["status"]
    if status in ("refuted", "refuted_confirmed"):
        return "refuted"
    if status in ("refuted_lean_only", "refuted_under_model"):
        return status
    if status in ("ungrounded_shadow_blocked", "open_unverified"):
        return "proof_open"
    if not row["entrypoints"]:
        return "endpoint_unresolved"
    if row.get("hypothesis"):
        if row.get("ai_review", {}).get("status") == "flagged":
            return "flagged_hypothesis"
        return "advisory_hypothesis"
    if not row.get("predicate"):
        return "predicate_missing"
    if row["intent"] == "open" or (judge and row["intent"] != "matched"):
        return "intent_open"
    if status not in ("proved", *CHECKED):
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
              "source_report", "model_status", "model_evidence", "sha256", "dependencies_sha256", "ai_review", "hypothesis",
              "sdk_semantics", "bridge", "lean_checks", "theorem_types", "receipt", "predicate") if k in row}
    receipts = []
    for check in row.get("checks", []):
        if check.get("statement_sha256") and check.get("proof_sha256"):
            receipts.append(dict(
                origin="source",
                endpoint=check.get("endpoint", ""),
                theorem=check.get("root") or check.get("theorem") or row["id"],
                status=check.get("status", row["status"]),
                statement_sha256=check.get("statement_sha256"),
                proof_sha256=check.get("proof_sha256"),
                axioms=check.get("axioms") or ["propext", "Quot.sound", "Classical.choice"],
            ))
    if isinstance(row.get("bridge"), dict) and row["bridge"].get("status") == "bridged_to_extraction":
        b = row["bridge"]
        tname = b.get("theorem", "")
        receipts.append(dict(
            origin="draft_bridge",
            endpoint=", ".join(row.get("entrypoints", [])),
            theorem=tname,
            status=b["status"],
            statement_sha256=(row.get("theorem_types") or {}).get(tname),
            receipt=b.get("receipt"),
            axioms=["propext", "Quot.sound", "Classical.choice"],
        ))
    for lc in row.get("lean_checks", []):
        receipts.append(dict(
            origin="llbc_accounting",
            endpoint=", ".join(row.get("entrypoints", [])),
            theorem=lc.get("method") or lc.get("change") or row["id"],
            status="proved" if lc.get("ok") else "open",
            axioms=lc.get("axioms") or [],
        ))
    if receipts:
        result["lean_receipts"] = receipts
    for evidence in (row, *row.get("checks", [])):
        for key in ("successful_calls", "history_accounting"):
            if key in evidence:
                result[key] = evidence[key]
    result["disposition"] = _disposition(row, judge)
    result["diagnostics"] = issues
    result["assumptions"] = assumptions
    return result


def accounting(report):
    """Report unproved obligations separately from the required-property verdict.

    A source proof for another property on the same endpoint cannot discharge
    a draft. Current storage and transfer backends supply conditional evidence.
    """
    repo = report["repository"]
    scope = repo.get("storage_inference", {})
    missing = {}
    for target in repo["inventory"]:
        row = scope.get(target)
        if row is None:
            missing[target] = "not_assessed"
        elif row["status"] != "drafted":
            missing[target] = row["status"]
    obligations = []
    for group, rows in (("requirement", report["obligations"]), ("inference", repo["inferences"])):
        for row in rows:
            if row.get("kind") != "accounting" and row.get("source") not in ("storage", "transfer"):
                continue
            status = row["status"]
            if status in ("refuted", "refuted_confirmed"):
                outcome = "refuted"
            elif status in ("refuted_lean_only", "refuted_under_model"):
                outcome = "open"
            elif (group == "inference" and status == "proved" and row.get("lean_checks")
                  and all(c.get("ok") for c in row["lean_checks"])):
                outcome = "proved"
            elif row.get("replay") != "passed":
                outcome = "open"
            elif status in CHECKED:
                outcome = "conditional"
            elif (group == "requirement" and status == "proved" and row.get("entrypoints")
                  and row.get("predicate") and row.get("intent") in ("locked", "matched")
                  and _disposition(row, report["independent_judge"]) == "proved"):
                outcome = "proved"
            else:
                outcome = "open"
            item = dict(id=row["id"], group=group, endpoints=row["entrypoints"], outcome=outcome)
            if outcome == "refuted" and row.get("counterexample"):
                item.update(counterexample=row["counterexample"], predicate=row.get("predicate"),
                            evidence=row.get("model_report"))
            obligations.append(item)
    counts = Counter(item["outcome"] for item in obligations)
    verdict = "incomplete"
    if counts["refuted"]:
        verdict = "refuted"
    elif obligations and not missing and counts["proved"] == len(obligations):
        verdict = "listed_claims_proved"
    return dict(status=verdict, counts=dict(counts), missing=missing, obligations=obligations)


def assurance(report):
    """Count distinct endpoints per evidence type without upgrading the underlying verdict."""
    inventory = set(report["repository"]["inventory"])
    endpoints = {name: dict(source=[], adapter=[], model=[], unresolved=[]) for name in sorted(inventory)}

    def pinned(value):
        return isinstance(value, str) and re.fullmatch("[0-9a-f]{64}", value)

    for row in report["obligations"]:
        disposition = _disposition(row, report["independent_judge"])
        targets = set(row["entrypoints"])
        checks = row.get("checks", [])
        for target in sorted(inventory & targets):
            scope = "unresolved"
            if targets <= inventory and row["intent"] in ("locked", "matched"):
                if (disposition in CHECKED and row.get("model_report")
                        and pinned(row.get("receipt")) and row.get("theorem_types")):
                    scope = "model"
                elif (disposition == "proved" and row.get("source_report")
                      and {c.get("endpoint") for c in checks} == targets):
                    local = [c for c in checks if c["endpoint"] == target]
                    if all(c.get("replay") == "passed" and c.get("root") and
                           c.get("status") in ("proved_under_assumptions", "checked_under_adapter") and
                           all(pinned(c.get(k)) for k in ("statement_sha256", "proof_sha256", "frozen_sha256"))
                           for c in local):
                        if any(c.get("scope") == "adapter" or c["status"] == "checked_under_adapter" for c in local):
                            scope = "adapter"
                        elif all(c.get("scope") == "source" for c in local):
                            scope = "source"
            endpoints[target][scope].append(row["id"])
    return dict(endpoints=endpoints, total=len(inventory),
                counts={key: sum(bool(v[key]) for v in endpoints.values())
                        for key in ("source", "adapter", "model", "unresolved")},
                without_source=[name for name, v in endpoints.items() if not v["source"]],
                production_differential="not_assessed", production_host="open", compiled_execution="open")


def summary(report):
    """Keep protocol suggestions separate from the obligations controlling the exit code."""
    repository = report["repository"]
    goals = [_entry(row, report["independent_judge"]) for row in report["obligations"]]
    advice = [_entry(row, False) for row in repository["inferences"]]
    inventory = sorted(repository["inventory"])
    covered = {target for goal in goals for target in goal["entrypoints"]}
    scope = {k: repository[k] for k in ("packages", "excluded_packages", "storage_inference",
                                        "llbc_effects", "arg_validation", "cross_contract")
             if k in repository}
    if "strict" in report:
        scope["strict"] = report["strict"]
    if "sdk_semantics" in report:
        scope["sdk_semantics"] = report["sdk_semantics"]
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
    lean_receipts = [dict(claim=row["id"], **rec) for row in goals + advice for rec in row.get("lean_receipts", [])]
    return dict(**scope, assurance=assurance(report), accounting=accounting(report), format=FORMAT, status=report["status"], exit_code=report["exit_code"],
                mode=report["mode"], inventory=inventory, require_coverage=report["require_coverage"],
                uncovered=sorted(set(inventory) - covered), requirements=goals, advisory=advice,
                lean_receipts=lean_receipts,
                counts=dict(Counter(goal["disposition"] for goal in goals)),
                assumptions=report["assumptions"], diagnostics=report["diagnostics"])


def _cell(value):
    return html.escape(" ".join(str(value).split())).replace("|", "&#124;")


def _markdown(data):
    lines = ["# Repository verification", "",
             f"Requirements **{data['status']}** · Exit {data['exit_code']} · Endpoints {len(data['inventory'])} · "
             f"Requirements {len(data['requirements'])}", "",
             "Proof status concerns the stated model. Inferred rules describe code behavior. "
             "Production host and compiled execution correspondence remain open.", ""]
    if data.get("sdk_semantics", {}).get("packages"):
        lines.extend(["## SDK versions", "", "| Package | SDK | Host | Toolchain | Semantics | Note |",
                      "|---|---|---|---|---|---|"])
        for name, row in sorted(data["sdk_semantics"]["packages"].items()):
            tool = row.get("toolchain_applied") or (f"{row['toolchain']} (not installed)" if row.get("toolchain")
                                                    else "ambient (unverified)")
            lines.append(f"| {_cell(name)} | {_cell(', '.join(row['sdk']) or 'none')} | "
                         f"{_cell(', '.join(row['host']) or 'unresolved')} | {_cell(tool)} | "
                         f"{_cell(row['semantics'])} | {_cell(row.get('assumption') or 'modeled')} |")
        lines.extend(["", _cell(data["sdk_semantics"]["host_assumption"]), ""])
    if "strict" in data:
        strict = data["strict"]
        lines.extend(["## Strict verification", "", f"**{strict['status']}**", ""])
        for name, package in strict["packages"].items():
            lines.append(f"- {_cell(name)} · {len(package.get('statements', {}))} replayed codec statements · "
                         f"{len(package.get('trait_statements', {}))} conversion projection statements "
                         f"({_cell(package.get('trait_status', 'open'))}) · "
                         f"{len(package.get('imports', []))} module imports "
                         f"({_cell(package.get('import_inventory', 'open'))})")
            native = package.get("native_codec", {})
            if native:
                lines.append(f"  - Native SDK dictionary checks · {_cell(native['status'])}")
                for slot, binding in native.get("slots", {}).items():
                    detail = binding.get("dependency") or binding.get("reason")
                    lines.append(f"    - {_cell(slot)} · {_cell(binding['status'])} · {_cell(detail)}")
            guest = package.get("guest_address", {})
            if guest and guest["status"] != "not_applicable":
                lines.append(f"  - Wasm-target Rust Address conversions · {_cell(guest['status'])}")
                for slot, binding in guest.get("slots", {}).items():
                    if binding["type"] == "Address":
                        detail = binding.get("dependency") or binding.get("reason")
                        lines.append(f"    - {_cell(slot)} · {_cell(binding['status'])} · {_cell(detail)}")
            lines.extend(f"  - {_cell(d)}" for d in package.get("diagnostics", []))
        lines.extend(["", "| Endpoint | Storage model | Wasm-target storage projection | Unresolved dependency records | Open verification work |",
                      "|---|---|---|---:|---|"])
        for target, row in strict["endpoints"].items():
            projection = row.get("transition", {})
            detail = projection.get("status", "open")
            if "writes" in projection:
                operation = f"{projection['writes']} writes" if projection["writes"] else "map read"
                if "operation" in projection:
                    operation = f"{projection['durability']} {projection['operation']}"
                detail += f" ({operation}, {len(projection.get('statements', {}))} model claims)"
            if projection.get("chains"):
                detail += " · after " + ", ".join(projection["chains"])
            if projection.get("diagnostic"):
                detail += " · " + projection["diagnostic"]
            cells = (target, row["storage_status"], detail, row["dependencies"]["unresolved"], ", ".join(row["open"]))
            lines.append("| " + " | ".join(map(_cell, cells)) + " |")
        for target, row in strict["endpoints"].items():
            policy = row.get("transition", {}).get("record_policy")
            if not policy:
                continue
            lines.extend(["", f"### Open record invariant · {_cell(target)}", ""])
            if "diagnostic" in policy:
                lines.append(_cell(policy["diagnostic"]))
                continue
            lines.append("The storage name selects this getter. The record must be present and decode successfully.")
            for writer in policy["writers"]:
                if writer.get("status") == "checked_under_model":
                    lines.append(f"- {_cell(writer['endpoint'])} · Input predicate proved under the storage model.")
                    continue
                obligation = ("Exclude successful removals of this key." if writer["operation"] == "remove" else
                              "Show that the stored input satisfies the predicate.")
                lines.append(f"- {_cell(writer['endpoint'])} · {obligation}")
            if policy.get("initialization", {}).get("status") == "checked_under_model":
                lines.append("A successful matching write establishes the predicate even for an absent record. "
                             "Recognized same-contract writers preserve it. Snapshot changes and "
                             "the initial state before that write remain open.")
            if policy.get("snapshots", {}).get("status") == "conditional_under_model":
                lines.append("Lean proved preservation when every snapshot passes checkBoundaries. "
                             "No concrete ledger receipts were checked by this report.")
            lines.append("Also open · " + ", ".join(_cell(x.replace("_", " ")) for x in policy["premises"]))
        lines.extend(["", "See `correspondence/report.json` for dependencies and assumptions.", ""])
    for row in data["requirements"]:
        model = row.get("model_evidence")
        if not model:
            continue
        pending = [o for o in model["obligations"] if o["status"] != "proved"]
        kinds = Counter(o["kind"] for o in pending)
        lines.extend([f"### Contract invariant · {_cell(row['id'])}", "",
                      f"Model replay **{_cell(model['replay'])}** · {len(model['statements'])} statements · "
                      f"{len(pending)} open obligation{'s' if len(pending) != 1 else ''}", "",
                      "The model checks are conditional. The requested implementation invariant remains open.", ""])
        lines.extend(f"- {_cell(kind)} · {n}" for kind, n in sorted(kinds.items()))
        lines.extend(["", f"See `{_cell(row['model_report'])}` for premises and theorem dependencies.", ""])
    evidence = data["assurance"]
    count = evidence["counts"]
    lines.extend(["## Replayed requirements by endpoint", "",
                  f"**{count['source']}/{evidence['total']}** endpoints have a replayed source claim under assumptions. "
                  f"{count['adapter']} have adapter evidence and {count['model']} have requirements settled by a model check. "
                  f"{count['unresolved']} have unresolved or refuted requirements.", "",
                  "Counts overlap. One proved claim does not settle other requirements. "
                  "This workflow does not assess production differential tests.", ""])
    if evidence["without_source"]:
        lines.extend(["Endpoints without a replayed source claim", ""])
        lines.extend("- " + _cell(name) for name in evidence["without_source"])
        lines.append("")
    section = data["accounting"]
    counts = section["counts"]
    lines.extend([f"**Accounting checks · {section['status']}**", "",
                  f"Source-proved {counts.get('proved', 0)} · Conditional {counts.get('conditional', 0)} · "
                  f"Open {counts.get('open', 0)} · Refuted {counts.get('refuted', 0)} · "
                  f"Endpoints without a storage draft {len(section['missing'])}", "",
                  "The run verdict above covers requested properties. Accounting drafts, missing "
                  "coverage and conditional proofs cannot establish full accounting correctness.", ""])
    if section["missing"]:
        lines.extend(["### Missing storage coverage", ""])
        lines.extend(f"- {_cell(k)} · {_cell(v)}" for k, v in sorted(section["missing"].items()))
        lines.append("")
    if section["obligations"]:
        lines.extend(["| Accounting obligation | Endpoints | Origin | Evidence |", "|---|---|---|---|"])
        for item in section["obligations"]:
            cells = (item["id"], ", ".join(item["endpoints"]), item["group"], item["outcome"])
            lines.append("| " + " | ".join(map(_cell, cells)) + " |")
        lines.append("")
    acct_rows = [row for row in data["requirements"] + data["advisory"] if row.get("kind") == "accounting"]
    if acct_rows:
        lines.extend(["### Accounting math proofs & refutations", "",
                      "| Obligation | Endpoint | Operation | Status | Details | Axioms |",
                      "|---|---|---|---|---|---|"])
        for row in acct_rows:
            op = (row.get("predicate") or {}).get("operation", "—")
            checks = row.get("lean_checks") or []
            details = []
            for lc in checks:
                if "method" in lc:
                    details.append(f"{lc['method']}: {lc.get('actual')} vs {lc.get('required')}")
                elif "change" in lc:
                    details.append(str(lc["change"]))
            axioms = sorted({a for lc in checks for a in lc.get("axioms", [])})
            cells = (row["id"], ", ".join(row["entrypoints"]), op, row["status"],
                     "; ".join(details) or "—", ", ".join(axioms) or "—")
            lines.append("| " + " | ".join(map(_cell, cells)) + " |")
        lines.append("")
    refuted = [item for item in section["obligations"] if item.get("counterexample")]
    if refuted:
        lines.extend(["### Refuted accounting drafts", "",
                      "Lean checked the negation of each draft at the witness below, under the extracted "
                      "effect model. Equal arguments denote the same storage key. Either the code violates "
                      "the reconciliation or the draft does not describe intended behavior; review both.", ""])
        for item in refuted:
            w = item["counterexample"]
            args = ", ".join(f"{k}={v}" for k, v in w["arguments"].items())
            alias = "; ".join(" = ".join(group) for group in w.get("aliases", [])) or "none"
            lines.append(f"- **{_cell(item['id'])}** {_cell(', '.join(item['endpoints']))}: "
                         f"arguments {_cell(args)}, aliased {_cell(alias)}, initial map {_cell(w['pre'] or 'empty')}, "
                         f"key {w['key']} ends at {w['post']}. Evidence `{_cell(item.get('evidence') or '—')}`.")
        lines.append("")
    histories = [(row["id"], field, entry) for row in data["requirements"] + data["advisory"]
                 for field, entry in sorted(row.get("history_accounting", {}).items())]
    if histories:
        lines.extend(["### Cumulative storage changes", "",
                      "Each checked field tracks its initial value plus the sum of changes from "
                      "successful calls in the model. Failed calls contribute zero. "
                      "Open fields have no such proof. The JSON report lists the formula for each method.", "",
                      "| Claim | Storage field | Evidence | Theorem | Unsupported transitions |",
                      "|---|---|---|---|---|"])
        for claim, field, entry in histories:
            cells = (claim, field, entry.get("status", "open"), entry.get("theorem", "—"),
                     ", ".join(entry.get("unsupported_transitions", [])) or "—")
            lines.append("| " + " | ".join(map(_cell, cells)) + " |")
        lines.append("")
    calls = [(row["id"], method, check) for row in data["requirements"] + data["advisory"]
             for method, check in sorted(row.get("successful_calls", {}).items())]
    if calls:
        lines.extend(["### Successful calls in the slot model", "",
                      "A witness shows one successful execution after initialization. "
                      "Open means the bounded search found no witness.", "",
                      "| Claim | Method | Status | Checked trace |", "|---|---|---|---|"])
        for claim, method, check in calls:
            trace = " → ".join(step["endpoint"] + "(" +
                               ", ".join(f"{k}={v}" for k, v in step["arguments"].items()) + ")"
                               for step in check.get("trace", []))
            lines.append("| " + " | ".join(map(_cell, (claim, method, check["status"], trace or "—"))) + " |")
        lines.append("")
    if "packages" in data:
        lines.extend(["Selected packages — " + _cell(", ".join(data["packages"])),
                      "", "Excluded contract packages — " + _cell(", ".join(data["excluded_packages"]) or "none"), ""])
    if "endpoints" in data:
        t_counts = Counter(item["translation"] for item in data["endpoints"].values())
        t_summary = " · ".join(f"{k} {v}" for k, v in sorted(t_counts.items()))
        lines.extend(["## Endpoint coverage", "",
                      f"Translation status: {_cell(t_summary or 'none')}. "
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
                      "Zero drafts leave this pass without a storage claim for the method.", ""])
        if data.get("llbc_effects"):
            diff_counts = Counter(
                row.get("comparison", row.get("status", "unknown"))
                for row in (data["llbc_effects"].get("endpoints") or {}).values()
            )
            if diff_counts:
                summary_txt = " · ".join(f"{k} {v}" for k, v in sorted(diff_counts.items()))
                lines.extend([f"LLBC differential: {_cell(summary_txt)}.", ""])
        lines.extend(["| Endpoint | ABI outputs | Inference | Drafts | Details |",
                      "|---|---|---|---:|---|"])
        for name, row in sorted(data["storage_inference"].items()):
            info = list(row.get("diagnostics", []))
            if row.get("helper_calls"):
                info.append("Forwarded via " + " → ".join(h["path"] for h in row["helper_calls"]))
            if row.get("inlined_helpers"):
                info.append("Inlined " + ", ".join(h["path"] for h in row["inlined_helpers"]))
            if row.get("helper_effects"):
                info.append(f"{len(row['helper_effects'])} reachable helper storage sites")
            cells = (name, row["outputs"], row["status"], row["drafts"], " ".join(info))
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
    bridged = [row for row in data["requirements"] + data["advisory"] if isinstance(row.get("bridge"), dict)]
    if bridged:
        lines.extend(["## Bridged extraction drafts", "",
                      "| Draft | Endpoints | Status | Theorem | Receipt |",
                      "|---|---|---|---|---|"])
        for row in bridged:
            b = row["bridge"]
            rcpt = (b.get("receipt") or "")[:12] or b.get("reason", "—")
            cells = (row["id"], ", ".join(row["entrypoints"]), b.get("status", "open"), b.get("theorem", "—"), rcpt)
            lines.append("| " + " | ".join(map(_cell, cells)) + " |")
        lines.append("")
    hypotheses = [row for row in data["requirements"] + data["advisory"] if row.get("hypothesis")]
    if hypotheses:
        lines.extend(["## Provider hypotheses", "",
                      "Advisory provider hypotheses do not earn proof credit or alter requirement verdicts.", "",
                      "| ID | Endpoints | Disposition | AI review | Description |",
                      "|---|---|---|---|---|"])
        for row in hypotheses:
            review_status = (row.get("ai_review") or {}).get("status", "unreviewed")
            cells = (row["id"], ", ".join(row["entrypoints"]), row["disposition"], review_status,
                     row.get("description") or "—")
            lines.append("| " + " | ".join(map(_cell, cells)) + " |")
        lines.append("")
    if data.get("arg_validation"):
        lines.extend(["## Parameter Validation Matrix", "",
                      "| Endpoint | Parameter | Type | Class | Guard Order | Status | Missing Checks | Native Replay |",
                      "|---|---|---|---|---|---|---|---|"])
        for row in data["arg_validation"]:
            ep_name = ", ".join(row.get("entrypoints") or [])
            missing = ", ".join(row.get("missing_checks") or []) or "—"
            rep_status = (row.get("witness_replay") or {}).get("status", "skipped")
            cells = (ep_name, row.get("parameter", "—"), row.get("parameter_type", "—"),
                     row.get("finding_class", "—"), row.get("guard_order", "—"),
                     row.get("status", "open_unverified"), missing, rep_status)
            lines.append("| " + " | ".join(map(_cell, cells)) + " |")
        lines.append("")
    if data.get("cross_contract"):
        cc = data["cross_contract"]
        edges = cc.get("verified_edges") or cc.get("edges") or []
        lines.extend(["## Cross-Contract Verification Graph", "",
                      f"Contracts {len(cc.get('contracts') or [])} · Edges {len(edges)}", ""])
        if edges:
            lines.extend(["| Edge ID | Caller | Callee | Dispatch Kind | Status |", "|---|---|---|---|---|"])
            for edge in edges:
                caller_lbl = (f"{edge['caller_pkg']}::{edge['caller_ep']}" if edge.get("caller_pkg") and edge.get("caller_ep")
                              else edge.get("caller_endpoint") or edge.get("caller") or "—")
                callee_lbl = (f"{edge.get('callee_pkg') or edge.get('callee_kind') or '?'}::{edge['callee_ep']}"
                              if edge.get("callee_ep") else
                              f"{edge.get('callee_contract', '?')}::{edge.get('callee_endpoint', '?')}")
                cells = (edge.get("edge_id") or edge.get("id") or "—",
                         caller_lbl,
                         callee_lbl,
                         edge.get("dispatch_kind") or edge.get("callee_kind") or "direct",
                         edge.get("status", "open"))
                lines.append("| " + " | ".join(map(_cell, cells)) + " |")
            lines.append("")
    blocked = [r for r in data["requirements"] + data["advisory"]
               if r.get("status") in ("ungrounded_shadow_blocked", "open_unverified")]
    if blocked:
        lines.extend(["## Fail-Closed Blocked & Open Diagnostics", ""])
        for row in blocked:
            lines.append(f"- **{_cell(row['id'])}** (`{_cell(row['status'])}`): "
                         + _cell("; ".join(row.get("diagnostics") or ["no Funs.lean proof binding"])))
        lines.append("")
    if data.get("lean_receipts"):
        lines.extend(["## Lean standard-axiom receipts", "",
                      "| Claim | Endpoint | Origin | Theorem / Check | Status | Pin | Axioms |",
                      "|---|---|---|---|---|---|---|"])
        for rec in data["lean_receipts"]:
            pin = (rec.get("statement_sha256") or rec.get("receipt") or "")[:12] or "—"
            axioms = ", ".join(rec.get("axioms") or []) or "—"
            cells = (rec["claim"], rec.get("endpoint") or "—", rec["origin"], rec.get("theorem") or "—",
                     rec.get("status", "—"), pin, axioms)
            lines.append("| " + " | ".join(map(_cell, cells)) + " |")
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
        outcome = None if disposition in ("proved", *CHECKED) else "failure"
        testcase("requirements", row["id"], outcome, disposition, row["diagnostics"])
    if "strict" in data:
        for name, entry in data["strict"]["endpoints"].items():
            policy = entry.get("transition", {}).get("record_policy")
            if policy:
                reasons = [policy["diagnostic"]] if "diagnostic" in policy else [
                    *policy["premises"], *(w["endpoint"] + " · " + w["premise"] for w in policy["writers"]
                                           if w.get("status") != "checked_under_model")]
                testcase("record_invariant", name, "failure", "open", reasons)
            if entry["open"]:
                testcase("correspondence", name, "failure", "incomplete", entry["open"])
    for row in data["advisory"]:
        testcase("advisory", row["id"], "skipped", row["disposition"], row["diagnostics"])
    for endpoint in data["uncovered"]:
        testcase("coverage", endpoint, "failure" if data["require_coverage"] else "skipped",
                 "uncovered", [])
    section = data["accounting"]
    if data.get("storage_inference") is not None:
        for target, reason in sorted(section["missing"].items()):
            testcase("accounting", target, "skipped", reason, [])
        for item in section["obligations"]:
            if item["outcome"] == "refuted":
                testcase("accounting", item["group"] + "." + item["id"], "failure",
                         "refuted", item["endpoints"] + [str(item.get("counterexample", ""))])
            elif item["outcome"] != "proved":
                testcase("accounting", item["group"] + "." + item["id"], "skipped",
                         item["outcome"], item["endpoints"])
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
    md_text = _markdown(data)
    paths[1].write_text(md_text, encoding="utf-8")
    (out / "REPORT.md").write_text(md_text, encoding="utf-8")
    _junit(data).write(paths[2], encoding="utf-8", xml_declaration=True)
    return paths
