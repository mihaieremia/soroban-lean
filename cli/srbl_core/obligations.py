"""Combine independent requirement sources without changing the v1 source driver.

An obligation is a draft. Its digest identifies the inputs, including the ABI
and provenance. Only a separate Lean check can provide proof evidence.
"""
from copy import deepcopy
from hashlib import sha256
import re

from . import design as grammar, formula, spec_input, storage_effects
from .evidence import fingerprint
from .execution import CheckError, require
from .infer import infer
from .manifest import string, string_list

FORMAT = "srbl-obligations-v1"


def _seal(item):
    result = deepcopy({k: v for k, v in item.items() if k != "sha256"})
    return dict(result, sha256=fingerprint(result))


def _check(item):
    require(item.get("sha256") == _seal(item)["sha256"], "obligation inputs changed")


def _domain(predicate, abi):
    """Check scalar shapes before sending work to the proof pipeline."""
    if "typed" in predicate:
        return {"requires": predicate["typed"].get("requires", [])}
    if "predicate" in predicate:
        return {"state": predicate["predicate"]}
    if "proposition" in predicate:
        return {"declared_by": "proposition"}
    op = predicate["operation"]
    for target, signature in abi.items():
        inputs = signature["inputs"]
        require([i["type"] for i in inputs] == ["u32", "u32"], f"{target} needs two u32 inputs")
        if op in ("fee-floor", "fee-ceiling"):
            require([i["name"] for i in inputs] == ["amount", "rate"] and
                    signature["outputs"] == [{"tuple": {"value_types": ["u32", "u32"]}}],
                    f"{target} has incompatible fee ABI")
        else:
            require(signature["outputs"] == ["u32"], f"{target} needs u32 output")
    if op in ("fee-floor", "fee-ceiling"):
        return {"rate": [0, predicate["denominator"]]}
    expr = formula.parse(formula.operation(op, predicate.get("formula"), None), native=True)
    return {"conditions": list(expr.conditions), "witness": list(expr.example[:2])}


def _validate(scan, record):
    """Use the source compiler for typed rules and induction obligations."""
    prop = _property(record)
    choices, _ = spec_input.compile_spec(
        dict(format=spec_input.FORMAT, entrypoints=record["entrypoints"], properties=[prop]), scan)
    for rules in choices.values():
        for rule in rules:
            if "unsupported" in rule:
                raise CheckError(rule["unsupported"])
    return _domain(record["predicate"], record["abi"])


def _property(record):
    prop = {field: record[field] for field in ("id", "kind", "description", "locked")}
    if record["entrypoints"]:
        prop["entrypoints"] = record["entrypoints"]
    # A rejected clause must block its scope even if another parser
    # would happen to accept its description as a simpler rule.
    if record["status"] == "open":
        return dict(prop, kind="rule", operation="unresolved")
    return dict(prop, **record["predicate"])


def _design_rows(text, inventory):
    digest = sha256(text.encode()).hexdigest()
    text = text.removeprefix("\ufeff")
    lines = [text.rstrip("\r\n")] if grammar.FEE_POLICY.fullmatch(" ".join(text.split())) else text.splitlines()
    for number, line in enumerate(lines, 1):
        if not line.strip() or re.match(r"^#{1,6}\s+", line.strip()):
            continue
        row = dict(id=f"design-L{number}", description=line.strip(), locked=True,
                   citation=f"design#L{number} sha256={digest}")
        try:
            proposal = grammar._proposal(line, inventory)
            yield dict(row, kind=proposal.pop("kind"), entrypoints=proposal.pop("entrypoints"),
                       predicate=proposal)
        except CheckError as error:
            # Missing or ambiguous names must not let an agent select another method.
            match = grammar.RULE.fullmatch(grammar.BULLET.sub("", line.strip()))
            targets = []
            if match:
                try:
                    targets = [grammar._resolve(match[1], inventory)]
                except CheckError:
                    pass
            yield dict(row, kind="rule", entrypoints=targets, predicate=None, diagnostics=[str(error)])


def _record(source, row, inventory, scan, dependencies, effects):
    targets = row["entrypoints"]
    abi = {t: inventory[t] for t in targets}
    record = dict(row, source=source, packages=sorted({t.split("::")[0] for t in targets}),
                  abi=abi, domain=None, assumptions=[], dependencies=dependencies,
                  effects={t: effects[t] for t in targets if t in effects},
                  status="ready", proof="open", intent="unconfirmed", correspondence="open")
    record.setdefault("diagnostics", [] if row["predicate"] is not None else ["unrecognized requirement"])
    if not record["diagnostics"]:
        try:
            record["domain"] = _validate(scan, record)
        except CheckError as error:
            record["diagnostics"].append(str(error))
    if record["diagnostics"]:
        record["status"] = "open"
    record["resolvable"] = (record["predicate"] is None and len(targets) == 1
                            and source in ("json", "design"))
    return _seal(record)


def _inference(scan, selected, sources, inferred, index=None):
    """Return patterns, per-method source pins and typed storage observations."""
    patterns, pins, effects = {}, {}, {}
    for package, text in sources.items():
        require(package in scan["packages"] and isinstance(text, str), "expected scanned Rust package sources")
        methods = [t.split("::")[1] for t in selected if t.split("::")[0] == package]
        if not methods:
            continue
        for method in methods:
            target = f"{package}::{method}"
            if index is not None:
                resolution = index["resolved"][target]
                if resolution["status"] != "resolved":
                    continue
                method_source = resolution["source"]
                pins[target] = resolution["source_sha256"]
                if resolution.get("guards"):
                    # A rule read from the literal method would omit its guard.
                    continue
            else:
                method_source = text
                pins[target] = sha256(text.encode()).hexdigest()
            analysis = storage_effects.extract(method_source, [method], address_keys=True)
            observation = analysis["endpoints"].get(method, {})
            if observation.get("effects"):
                effects[target] = dict(reads=observation["reads"], writes=observation["writes"],
                                       operations=observation["effects"], correspondence="open")
            rule = infer(method_source, method)
            if rule:
                patterns[target] = rule
    for target, rule in inferred.items():
        require(target in selected and isinstance(rule, dict) and rule and
                not rule.keys() & spec_input.COMMON, "invalid inferred rule or target outside scope")
        require(target not in patterns or patterns[target] == rule, f"conflicting pattern inputs for {target}")
        patterns[target] = rule
    return patterns, pins, effects


def _report(selected, inventory, records):
    diagnostics = [f"{r['id']}: {issue}" for r in records for issue in r["diagnostics"]]
    for pattern in records:
        if pattern["source"] != "inferred":
            continue
        target, = pattern["entrypoints"]
        for claim in records:
            if (claim["locked"] and target in claim["entrypoints"] and claim["predicate"]
                    and claim["predicate"] != pattern["predicate"]):
                diagnostics.append(f"{target}: inferred rule differs from locked {claim['id']}")
    return _seal(dict(format=FORMAT, selected=sorted(selected), excluded=sorted(set(inventory) - set(selected)),
                      obligations=records, diagnostics=diagnostics))


def _json_predicate(prop, targets, inventory, extended):
    fields = {k: v for k, v in prop.items() if k not in spec_input.COMMON}
    if fields:
        return fields
    rule = spec_input._description(prop["description"])
    if "unsupported" not in rule:
        return rule
    if extended and len(targets) == 1:
        target, = targets
        try:
            return grammar._rule(prop["description"], inventory[target], target)
        except CheckError:
            pass
    return None


def collect(scan, spec=None, design=None, inferred=None, dependencies=None, *, sources=None, extended=True, index=None):
    """Combine JSON, line-oriented design requirements and optional source patterns.

    Supply package Rust text by package name, or precomputed predicates by
    qualified method name. An explicit JSON scope always bounds the run.
    """
    inventory = grammar._inventory(scan)
    require(design is None or isinstance(design, str), "expected design text")
    require(all(v is None or isinstance(v, dict) for v in (inferred, dependencies, sources)),
            "expected maps for inferred rules, dependencies and sources")
    pending, ids = [], set()
    selected, infer_all = sorted(inventory), False
    if spec is not None:
        _, summary = spec_input.compile_spec(spec, scan)
        selected, infer_all = summary["selected"], summary["infer"]
        digest = fingerprint(spec)
        for position, (prop, meta) in enumerate(zip(spec.get("properties", []), summary["properties"])):
            meta["entrypoints"] = meta.pop("selected")
            predicate = _json_predicate(prop, meta["entrypoints"], inventory, extended)
            ids.add(meta["id"])
            pending.append(("json", dict(meta, predicate=predicate,
                                         citation=f"spec#/properties/{position} sha256={digest}")))
    if design is not None:
        lines = list(_design_rows(design, inventory))
        require(lines, "no design requirements found")
        for row in lines:
            if not set(row["entrypoints"]) <= set(selected):
                row.update(diagnostics=["target outside selected JSON scope"], entrypoints=[])
            pending.append(("design", row))
    patterns, pins, effects = _inference(scan, selected, sources or {}, inferred or {}, index)
    covered = {target for _, row in pending for target in row["entrypoints"]}
    for target in selected:
        enabled = infer_all or target in (inferred or {}) or (spec is None and target not in covered)
        if target in patterns and enabled:
            pending.append(("inferred", dict(id=f"inferred:{target}", kind="rule", entrypoints=[target],
                            description=f"Inferred behavior of {target}", locked=False,
                            citation=f"pattern#{target} sha256={pins.get(target, fingerprint(patterns[target]))}",
                            predicate=patterns[target])))
        elif target not in covered or infer_all:
            # Explicit inference is an additional obligation even if the
            # method also has a supplied predicate. Preserve failed attempts.
            diagnostic = "no matching source pattern" if enabled else "missing property"
            pending.append(("abi", dict(id=f"abi:{target}", kind="rule", entrypoints=[target],
                            description=f"No rule for {target}", locked=False,
                            citation=f"abi#{target} sha256={fingerprint(inventory[target])}",
                            predicate=None, discoverable=enabled, diagnostics=[diagnostic])))
    records = []
    for source, row in pending:
        if source != "json":
            while row["id"] in ids:
                row["id"] = source + ":" + row["id"]
            ids.add(row["id"])
        deps = dict(dependencies or {})
        if pins:
            require("rust_sources" not in deps, "rust_sources is reserved for source pins")
            deps["rust_sources"] = {t: pins[t] for t in row["entrypoints"] if t in pins}
        if index is not None:
            from .source_resolution import receipt
            deps["source_locations"] = {t: receipt(index["resolved"][t]) for t in row["entrypoints"]}
            deps["helper_closures"] = {t: index["closures"][t]["sha256"] for t in row["entrypoints"]}
        records.append(_record(source, row, inventory, scan, deps, effects))
    return _report(selected, inventory, records)


def resolve(report, scan, record_id, predicate):
    """Return a new draft for an open clause. Never replace an existing claim."""
    _check(report)
    require(isinstance(predicate, dict) and predicate and
            predicate.keys() <= {"operation", "formula", "denominator", "typed"},
            "expected a structured rule candidate")
    inventory = grammar._inventory(scan)
    records = deepcopy(report["obligations"])
    matches = [r for r in records if r["id"] == record_id]
    require(len(matches) == 1, "unknown or duplicate obligation")
    record, = matches
    _check(record)
    require(record["resolvable"] and record["status"] == "open" and record["predicate"] is None,
            "cannot replace an existing or unscoped claim")
    require(set(inventory) == set(report["selected"] + report["excluded"]) and
            all(inventory.get(t) == abi for row in records for t, abi in row["abi"].items()),
            "changed ABI")
    record.update(predicate=deepcopy(predicate), status="ready", resolvable=False, diagnostics=[],
                  resolution={"source": "ai", "previous_sha256": record["sha256"]})
    record["domain"] = _validate(scan, record)
    record.update(_seal(record))
    return _report(report["selected"], inventory, records)


def to_spec(report, record_id=None):
    """Compile the selected records into an independent srbl-spec-v1 document."""
    require(report.get("format") == FORMAT, "expected an obligation report")
    records = [r for r in report["obligations"] if record_id is None or r["id"] == record_id]
    require(records and len({r["id"] for r in records}) == len(records), "missing or duplicate obligations")
    for record in records:
        _check(record)
    targets = sorted({t for r in records for t in r["entrypoints"]}) or report["selected"]
    return deepcopy(dict(format=spec_input.FORMAT, entrypoints=targets, infer=False,
                         properties=[_property(r) for r in records]))


def freeze(record, *, statement_sha256, root, assumptions, dependencies):
    """Bind the candidate to an independently elaborated type and its inputs."""
    _check(record)
    require(record["status"] == "ready" and string(root) and isinstance(statement_sha256, str)
            and re.fullmatch("[0-9a-f]{64}", statement_sha256), "expected a ready obligation and theorem hash")
    require(string_list(assumptions) and isinstance(dependencies, dict) and dependencies,
            "expected assumptions and dependency pins")
    return _seal(dict(format="srbl-frozen-obligation-v1", obligation=record, root=root,
                      statement_sha256=statement_sha256, assumptions=assumptions, dependencies=dependencies))
