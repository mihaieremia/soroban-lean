"""Compile srbl-spec-v1 intent to endpoint choices for the native source driver."""

from fnmatch import fnmatchcase
import re

from . import formula
from .execution import require
from .manifest import string, string_list

FORMAT = "srbl-spec-v1"
COMMON = {"id", "kind", "description", "locked", "entrypoints"}


def _names(keys):
    return [f"{package}::{method}" for package, method in sorted(keys)]


def _select(patterns, scope):
    require(string_list(patterns) and patterns, "entrypoints must be a nonempty array of patterns")
    selected = set()
    for pattern in patterns:
        matches = {(pkg, ep) for pkg, ep in scope
                   if fnmatchcase(f"{pkg}::{ep}" if "::" in pattern else ep, pattern)}
        require(matches, f"entrypoint pattern matched nothing in scope: {pattern}")
        selected.update(matches)
    return sorted(selected)


def _description(text):
    """Match whole sentences only. A condition or negation changes the requirement."""
    sentence = " ".join(text.lower().split()).removesuffix(".")
    for op, comparison, noun in (("min", "smaller", "minimum"), ("max", "larger", "maximum")):
        if re.fullmatch(rf"returns? (exactly )?the ({comparison} (input|value)|"
                        rf"{noun} of (the )?(two )?(inputs|values))", sentence):
            return dict(operation=op)
    for op, name in (("add", "sum"), ("mul", "product"), ("sub", "difference (first minus second)")):
        if sentence == f"on representable inputs, return the {name}":
            return dict(operation=op)
    return dict(unsupported="unsupported description, supply an explicit operation or Lean proposition")


def _rule(prop):
    fields = prop.keys() - COMMON
    if not fields:
        return _description(prop["description"])
    if "proposition" in fields:
        claim = prop["proposition"]
        require(fields == {"proposition"} and string(claim) and "{root}" in claim,
                "supply only a Lean proposition with {root}")
        return dict(proposition=claim)
    op = prop.get("operation")
    require(string(op), "expected an operation")
    if op in ("fee-floor", "fee-ceiling"):
        scale = prop.get("denominator")
        require(fields == {"operation", "denominator"} and type(scale) is int and 2 <= scale < 2**32,
                "expected a fee denominator between 2 and 4294967295")
        return dict(operation=op, denominator=scale)
    if op == "expr":
        require(fields == {"operation", "formula"}, "supply only operation expr and formula")
        formula.operation(op, prop["formula"], None)
        return dict(operation=op, formula=prop["formula"])
    require(fields == {"operation"}, "unexpected rule fields")
    if op not in ("min", "max", "add", "sub", "mul"):
        return dict(unsupported=f"unsupported operation: {op}")
    return dict(operation=op)


def compile_spec(doc, scan):
    """Return choices keyed by (package, endpoint) and a JSON-safe coverage summary.

    Inference is an additional choice (None), never a replacement for a supplied
    obligation. Property selectors are scoped to the document's selection.
    """
    require(isinstance(doc, dict) and doc.get("format") == FORMAT and
            doc.keys() <= {"format", "entrypoints", "infer", "properties"}, f"expected {FORMAT}")
    properties = doc.get("properties", [])
    infer = doc.get("infer", not properties)
    require(isinstance(properties, list) and type(infer) is bool and (properties or infer),
            "expected properties array and boolean infer, with at least one source of rules")
    abi = {}
    for package, project in scan["packages"].items():
        for ep in project["endpoints"]:
            key = package, ep["name"]
            require(key not in abi, f"duplicate endpoint {package}::{ep['name']}")
            abi[key] = ep["abi"]
    selected = _select(doc.get("entrypoints", ["*"]), abi)
    choices = {key: [] for key in selected}
    summary = dict(format=FORMAT, infer=infer, selected=_names(selected),
                   excluded=_names(abi.keys() - choices.keys()), properties=[])
    ids = set()
    for prop in properties:
        require(isinstance(prop, dict) and string(prop.get("id")) and string(prop.get("description")),
                "expected a property with id and description")
        pid = prop["id"]
        require(pid not in ids, f"duplicate property id: {pid}")
        ids.add(pid)
        kind, locked = prop.get("kind", "rule"), prop.get("locked", True)
        require(kind in ("rule", "invariant") and type(locked) is bool, "invalid property kind or locked")
        targets = _select(prop.get("entrypoints", ["*"]), selected)
        meta = dict(id=pid, kind=kind, description=prop["description"], locked=locked)
        summary["properties"].append(dict(**meta, selected=_names(targets)))
        if kind == "invariant":
            from .invariants import compile_invariant
            definition = {**prop, **meta}
            definition.pop("entrypoints", None)
            packages = {}
            for pkg, ep in targets:
                packages.setdefault(pkg, {})[ep] = abi[pkg, ep]
            for pkg, endpoints in packages.items():
                compiled = compile_invariant(definition, endpoints)
                require(compiled.keys() == endpoints.keys() and all(compiled.values()),
                        f"incomplete invariant coverage for {pid}")
                for ep, rules in compiled.items():
                    choices[pkg, ep].extend({**rule, **meta} for rule in rules)
        elif "typed" in prop:
            from .typed_rule import compile_rule
            require(prop.keys() - COMMON == {"typed"}, "supply only the typed expression")
            for key in targets:
                rule = dict(compile_rule(prop["typed"], abi[key]), typed=prop["typed"])
                choices[key].append(dict(source=prop["description"], **meta, **rule))
        else:
            rule = _rule(prop)
            for key in targets:
                choices[key].append(dict(source=prop["description"], **meta, **rule))
    for rules in choices.values():
        if infer:
            rules.append(None)
        elif not rules:
            rules.append(dict(unsupported="no supplied property and inference disabled"))
    return choices, summary
