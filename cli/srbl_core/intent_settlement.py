"""Settle declared storage intent against an endpoint's extracted effect program.

Inferred drafts restate the code, so a code defect yields a matching draft.
Declared intent comes from elsewhere: a user specification
(`srbl-map-intent-v1`) or a provider that saw only the interface
(`intent_drafts`). Each intent row is checked here with the map-draft model:
a concrete search over aliasing patterns, then Lean checks the claim or its
negation at the witness. Both verdicts concern the extracted effect model and
stay conditional on extraction and on production host correspondence.

Settlers are registered per predicate operation. `storage_frame` and
`storage_reconciliation` settle over Address-keyed integer or struct maps.
Another operation plugs in by adding a settler with the same signature.
"""
from itertools import count
import re
import subprocess

from . import map_drafts, state_candidates
from .evidence import fingerprint
from .execution import CheckError, require, write_json

FORMAT = "srbl-map-intent-v1"
REPORT = "srbl-intent-settlement-v1"
_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_-]{0,63}")
HOST = "Production host correspondence is assumed, not checked: the verdict concerns the extracted model."


def _effects(target, index):
    """The endpoint's effects, expanded through pinned helpers exactly as inferred drafts are."""
    site = (index or {}).get("resolved", {}).get(target)
    if not site or site.get("status") != "resolved":
        raise map_drafts.Unsupported("endpoint source unresolved")
    name = target.split("::")[-1]
    closure = (index.get("closures") or {}).get(target, {})
    analysis, forwarded, inlined = state_candidates.extract(map_drafts._source(site), name, closure)
    if forwarded:
        raise map_drafts.Unsupported("effects are forwarded through a helper chain")
    method = analysis["endpoints"].get(name)
    if analysis["status"] != "supported" or not method or method.get("status") == "blocked":
        raise map_drafts.Unsupported("endpoint effects outside the supported subset")
    return site, analysis, method, inlined


class Unchecked(Exception):
    """A witness whose reachability past skipped guards or calls is not confirmed."""

    def __init__(self, message, witness, evidence=None):
        super().__init__(message)
        self.witness, self.evidence = witness, evidence


def _reachability(prog, witness, target, method, fields, field, index, scan, directory):
    """Apply the inferred-draft rule: a refutation past skipped guards or calls needs native replay."""
    closure = (index.get("closures") or {}).get(target, {})
    ignored = set()
    if witness.get("unless"):
        reachable, ignored, reason = map_drafts._conditional_reachable(prog, witness, closure)
        if not reachable:
            raise Unchecked("conditional counterexample only: " + reason, witness)
    unchecked = map_drafts._unchecked_reachability(prog, ignored, closure)
    if not unchecked:
        return None
    if scan is None:
        raise Unchecked("counterexample reachability unchecked: skipped guard/call " + "; ".join(unchecked), witness)
    from . import witness_replay
    package, name = target.split("::", 1)
    abis = [ep["abi"] for ep in scan.get("packages", {}).get(package, {}).get("endpoints", []) if ep.get("name") == name]
    require(len(abis) == 1, "witness replay needs the scanned endpoint ABI")
    evidence = witness_replay.replay(scan, package, abis[0], method, fields, field, witness, closure,
                                     directory.parent / "witness-replay")
    if evidence.get("status") != "confirmed":
        raise Unchecked("counterexample not reached by native replay: "
                        + (evidence.get("reason") or "native replay produced no reason"), witness, evidence)
    return evidence


def _map_settler(row, predicate, index, directory, library, namespace, scan=None):
    target, = row["entrypoints"]
    site, analysis, method, inlined = _effects(target, index)
    collection = predicate["collection"]
    field = next((f for f, v in analysis["fields"].items()
                  if v["key"] == collection["field"] and v["storage"] == collection["storage"]), None)
    if field is None:
        raise map_drafts.Unsupported("declared map is not accessed by the endpoint")
    prog = map_drafts.program(method, analysis["fields"], field, collection.get("member"))
    for obs in predicate.get("observations", []):
        if obs["key"] not in prog["keys"]:
            raise map_drafts.Unsupported(f"{obs['key']} is not an Address argument")
        if obs["amount"] not in prog["ints"]:
            raise map_drafts.Unsupported(f"{obs['amount']} is not an integer argument")
    for key in predicate.get("relation", {}).get("excluding", []):
        if key not in prog["keys"]:
            raise map_drafts.Unsupported(f"{key} is not an Address argument")
    witness = map_drafts.counterexample(prog, predicate)
    replay = None
    if witness is not None:
        replay = _reachability(prog, witness, target, method, analysis["fields"], field, index, scan, directory)
    statement = (map_drafts.refutation("step", prog, predicate, witness) if witness
                 else map_drafts.claim("step", prog, predicate))
    entry = map_drafts._entry(prog)
    header = (f"import SorobanLean.ProofAudit\n\nnamespace {namespace}\n\n"
              f"def upd (m : Int → Option {entry}) (k : Int) (v : {entry}) : Int → Option {entry} :=\n"
              "  fun x => if x = k then some v else m x\n\n" + map_drafts.lean_program("step", prog) + "\n\n")
    signature = header + f"def claim : Prop := {statement}\n\nend {namespace}\n"
    body = (header + f"theorem claim : {statement} := by\n"
            + map_drafts.proof("step", prog, witness) + f"\n\nend {namespace}\n")
    theorem = f"{namespace}.claim"
    statement_sha256, proof_sha256 = map_drafts._check(directory, library, theorem, body, signature)
    assumptions = list(map_drafts.ASSUMPTIONS)
    if inlined:
        assumptions.append("Effects were expanded through pinned helper bodies: " + ", ".join(map(str, inlined)) + ".")
    if prog["opaque"]:
        assumptions.append("Computed locals " + ", ".join(prog["opaque"]) + " are free integers.")
    if prog["skipped"]:
        assumptions.append("Skipped effects (" + ", ".join(prog["skipped"]) + ") write no modeled storage.")
    return dict(witness=witness, replay=replay, theorem=theorem, statement=statement, statement_sha256=statement_sha256,
                proof_sha256=proof_sha256, assumptions=assumptions,
                dependencies=dict(source_sha256=site.get("source_sha256"), effects_sha256=fingerprint(analysis)))


SETTLERS = {"storage_frame": _map_settler, "storage_reconciliation": _map_settler}


def backend(index, library, out, scan=None):
    """A settlement backend for `intent_drafts.settle`: one numbered Lean check per intent row."""
    numbers = count()

    def settle_row(row):
        predicate = row.get("predicate") or {}
        settler = SETTLERS.get(predicate.get("operation"))
        if settler is None or len(row.get("entrypoints", [])) != 1:
            return dict(status="open", diagnostics=[f"intent settlement: no settler for {predicate.get('operation')}"])
        n = next(numbers)
        directory = out / "intents" / f"intent-{n}"
        try:
            result = settler(row, predicate, index, directory, library, f"Intent{n}", scan)
        except Unchecked as error:
            # Fail closed: an unreached witness never refutes the intent.
            return dict(status="open", diagnostics=[f"intent settlement: {error}"],
                        unchecked_counterexample=error.witness,
                        **({"witness_replay": error.evidence} if error.evidence else {}))
        except (map_drafts.Unsupported, CheckError, OSError, subprocess.TimeoutExpired) as error:
            return dict(status="open", diagnostics=[f"intent settlement: {error}"])
        witness = result["witness"]
        report = dict(format=REPORT, intent=row["id"], intent_source=row.get("source"),
                      predicate_sha256=fingerprint(predicate), verdict="refuted" if witness else "checked",
                      counterexample=witness, theorem=result["theorem"], statement=result["statement"],
                      statement_sha256=result["statement_sha256"], proof_sha256=result["proof_sha256"],
                      assumptions=result["assumptions"] + [HOST], dependencies=result["dependencies"])
        if result["replay"] is not None:
            report.update(reachability="replayed", witness_replay=result["replay"])
        report["sha256"] = fingerprint(report)
        write_json(directory / "report.json", report)
        status = "refuted_under_model" if witness else "checked_under_model"
        settled = dict(status=status, replay="passed", receipt=report["sha256"],
                       model_report=str((directory / "report.json").relative_to(out)),
                       theorem_types={result["theorem"]: result["statement_sha256"]},
                       assumptions=report["assumptions"], diagnostics=[])
        if witness:
            settled["counterexample"] = witness
        if result["replay"] is not None:
            settled.update(reachability="replayed", witness_replay=result["replay"])
        return settled
    return settle_row


def declared(document, scan):
    """Validate a user intent document. Returns locked, open requirement rows."""
    require(isinstance(document, dict) and document.get("format") == FORMAT
            and set(document) <= {"format", "intents"} and isinstance(document.get("intents"), list)
            and document["intents"], f"expected {FORMAT} with one or more intents")
    endpoints = {pkg + "::" + ep["name"] for pkg, p in scan["packages"].items() for ep in p["endpoints"]}
    seen, rows = set(), []
    for item in document["intents"]:
        require(isinstance(item, dict) and {"id", "endpoint", "map", "deltas"} <= set(item)
                <= {"id", "endpoint", "map", "deltas", "description"}, "intent needs id, endpoint, map and deltas")
        require(isinstance(item["id"], str) and _NAME.fullmatch(item["id"]) and item["id"] not in seen,
                "invalid or duplicate intent id")
        seen.add(item["id"])
        require(item["endpoint"] in endpoints, f"unknown endpoint {item['endpoint']}")
        require(isinstance(item["map"], dict) and {"field", "storage"} <= set(item["map"]) <= {"field", "storage", "member"}
                and all(isinstance(v, str) for v in item["map"].values()), "map needs field and storage")
        require(isinstance(item["deltas"], list) and all(
            isinstance(d, dict) and set(d) == {"key", "amount", "sign"} and d["sign"] in (1, -1)
            and type(d["sign"]) is int and isinstance(d["key"], str) and isinstance(d["amount"], str)
            for d in item["deltas"]), "each delta needs key, amount and sign 1 or -1")
        collection = dict(kind="map", field=item["map"]["field"], storage=item["map"]["storage"])
        if "member" in item["map"]:
            collection["member"] = item["map"]["member"]
        predicate = dict(operation="storage_reconciliation", declared="user", collection=collection,
                         observations=[dict(key=d["key"], amount=d["amount"], sign=d["sign"]) for d in item["deltas"]],
                         relation=dict(forall="key", missing=0, arithmetic="Int"))
        row = dict(id=item["id"], source="map_intent", kind="accounting", intent="locked", locked=True,
                   status="open", proof="open", entrypoints=[item["endpoint"]], correspondence="open", checks=[],
                   predicate=predicate, assumptions=[HOST], diagnostics=[],
                   description=item.get("description", f"Declared map reconciliation for {item['endpoint']}"))
        row["sha256"] = fingerprint(row)
        rows.append(row)
    return rows
