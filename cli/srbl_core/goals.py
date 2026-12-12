"""Authoring inputs and per-subject policy. The v1 manifest still owns execution."""
import json
import re

from .execution import require
from .manifest import shape, string, string_list

SCOPES = ("model", "extracted_source", "wasm_test", "bounded_replay", "wasm_fragment", "wasm_export")
VERDICTS = ("proved_under_assumptions", "passed", "refuted", "open", "unsupported", "tool_error")
PRIORITY = (2, 4, 1, 3, 0)
STATUS = {0: "satisfied", 1: "failed", 2: "error", 3: "incomplete", 4: "changed"}
NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9-]*")
TEXT = ("source", "statement", "inputs", "failure", "witness")
LISTS = ("endpoints", "requires", "assumptions", "observations")


def unique_object(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate JSON key")
    return obj


def load_goals(path, *, package=None, endpoints=None):
    data = json.loads(path.read_text(), object_pairs_hook=unique_object)
    shape(data, ("format", "package", "goals"), "goal document")
    require(data["format"] == "srbl-goals-v1", "unknown goals version")
    require(string(data["package"]) and NAME.fullmatch(data["package"]), "missing or invalid package")
    require(package is None or package == data["package"], "goals belong to a different package")
    require(isinstance(data["goals"], list) and data["goals"], "expected goals")
    ids = set()
    for goal in data["goals"]:
        require(isinstance(goal, dict) and goal.get("kind") in ("rule", "invariant"), "unknown goal kind")
        invariant = goal["kind"] == "invariant"
        extra = ("initial", "preserve") if invariant else ()
        shape(goal, ("id", "kind", *TEXT, *LISTS, *extra), "goal")
        key = goal["id"]
        require(string(key) and NAME.fullmatch(key) and key not in ids, "invalid or duplicate goal ID")
        ids.add(key)
        for field in TEXT:
            require(string(goal[field]), f"{key} needs {field}")
        for field in LISTS:
            items = goal[field]
            require(string_list(items) and len(items) == len(set(items)) and (items or field == "assumptions"),
                    f"{key} invalid {field}")
        names = set(goal["endpoints"])
        require(all(NAME.fullmatch(n) for n in names), "invalid endpoint")
        require(endpoints is None or names <= set(endpoints), f"{key} names unknown endpoints")
        require(set(goal["requires"]) <= set(SCOPES), f"{key} unknown scope")
        if invariant:
            require(endpoints is None or names == set(endpoints), f"{key} must cover every ABI transition")
            mapping = goal["preserve"]
            require(string(goal["initial"]) and isinstance(mapping, dict) and mapping.keys() == names
                    and all(map(string, mapping.values())), f"{key} requires initialization and exact preservation")
    return data


def verdict(scope, result):
    require(scope in SCOPES and result in VERDICTS, "invalid evidence")
    if result == "tool_error":
        return 2
    if result == "refuted":
        return 1
    expected = "passed" if scope in ("wasm_test", "bounded_replay") else "proved_under_assumptions"
    return 0 if result == expected else 3


def policy(claims, *, changed=False, errors=False):
    """Only call with freshly generated claims. Never load a verdict from a report."""
    codes = {0 if claims else 3}
    if changed:
        codes.add(4)
    if errors:
        codes.add(2)
    seen = set()
    for claim in claims:
        key = claim["id"]
        require(string(key) and key not in seen and string(claim["package"]) and claim["endpoints"]
                and string_list(claim["endpoints"]) and claim["requested"], "missing or ambiguous subject")
        seen.add(key)
        codes.update(verdict(s, claim["evidence"].get(s, "open")) for s in claim["requested"])
        if claim["missing"]:
            codes.add(3)
    return next(c for c in PRIORITY if c in codes)
