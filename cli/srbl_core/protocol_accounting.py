"""Infer conditional accounting checks from ordered effects and the scanned ABI.

A complete package inventory is required for induction. A transfer is scoped
to one invocation. No heuristic receives proof or user-intent credit here.
"""
from hashlib import sha256
from itertools import combinations
import re

from . import protocol_orbits, protocol_spreads, slot_inequalities, slot_invariants, slot_model, slot_relations
from . import effect_records, storage_effects, storage_invariants, transfer
from .effect_records import Get, Let, Set
from .evidence import fingerprint
from .execution import CheckError, require
from .infer import _spans, method_parser
from .pipeline import ERRORS

UNSIGNED = {"u32", "u64", "u128"}
ASSUMPTIONS = [
    "The selected ABI exhausts transitions and storage keys have distinct, faithful encodings.",
    "Slots remain live after initialization with no external writes or expiration.",
    "Integer arithmetic is checked and failed calls roll back atomically.",
    "Source, SDK and host correspondence remain open.",
]


def _map_spec(effects):
    """Classify roles by exact ordered effects, independent of method names."""
    state = {k: v["type"] for k, v in effects["fields"].items()}
    require(len(state) == 2, "expected a total and a map")
    total, = [k for k, ty in state.items() if ty in UNSIGNED]
    balances, = state.keys() - {total}
    ty = state[total]
    require(state[balances] == f"Map<Address,{ty}>", "different map value type")
    initial, steps = [], {}
    for method, row in sorted(effects["endpoints"].items()):
        for role in ("init", "credit", "debit", "transfer"):
            try:
                storage_invariants._check_action(row, role, total, balances, ty)
            except CheckError:
                continue
            if role == "init":
                initial.append(method)
            else:
                steps[method] = role
            break
        else:
            raise CheckError("unknown accounting transition")
    return dict(format="srbl-storage-invariant-v1", state=state, initializers=initial, transitions=steps,
                predicate={"eq": [{"storage": total}, {"sum": {"storage": balances}}]})


def _origin(raw, origins, inputs):
    if raw.startswith("(") and raw.endswith(")"):
        raw = raw[1:-1]
    binary = (re.fullmatch(r"(\w+)\.checked_(add|sub)\((\w+)\)\.unwrap\(\)", raw)
              or re.fullmatch(r"(\w+)([+-])(\w+)", raw))
    name = binary[1] if binary else raw
    require(name in origins, "value is not a tracked storage read")
    if binary:
        field, arg, _ = origins[name]
        require(arg is None and binary[3] in inputs, "unsupported delta")
        return field, binary[3], 1 if binary[2] in ("+", "add") else -1
    return origins[name]


def _selectors(row, origins, changes):
    """Match every result to a named observation, or omit the entire tuple."""
    values = row.get("result_expressions", [])
    if not values:
        return []
    reads = {e.result_index: e for e in effect_records.of(row)
             if isinstance(e, Get) and e.result_index is not None}
    selectors = []
    for index, value in enumerate(values):
        if index in reads:
            item = reads[index]
            require(item.bind == value, "result read mismatch")
            selectors.append({"post": item.field})
            continue
        if value.strip("()") in row["inputs"]:
            selectors.append({"argument": value.strip("()")})
            continue
        try:
            field, arg, sign = _origin(value, origins, row["inputs"])
        except CheckError:
            return []
        if arg is None:
            selectors.append({"pre": field})
        elif changes.get(field) == (arg, sign):
            selectors.append({"post": field})
        else:
            return []
    return selectors


def _deltas(row):
    """Recognize each write as a prior value updated by an unsigned argument."""
    origins, changes = {}, {}
    effects = effect_records.of(row)
    for item in effects:
        if isinstance(item, Get):
            if item.result_index is not None:
                continue
            if item.bind is None and item is effects[-1] and row["output"] in UNSIGNED:
                return changes, [{"post": item.field}]
            require(item.field not in changes, "read after write")
            require(item.bind is not None, "unbound read is supported only as the final unsigned result")
            origins[item.bind] = (item.field, None, 0)
            continue
        require(isinstance(item, (Let, Set)), f"unsupported {item.op} in a numeric update")
        term = _origin(item.value, origins, row["inputs"])
        if isinstance(item, Let):
            origins[item.bind] = term
        else:
            field, arg, sign = term
            require(field == item.field and field not in changes, "nonlocal update")
            changes[field] = (arg, sign)
    return changes, _selectors(row, origins, changes)


def _slot_spec(effects):
    """Find a relation whose change cancels or is monotone for every input."""
    fields = sorted(effects["fields"])
    require(2 <= len(fields) <= 16, "slot inference requires two to sixteen fields")
    # Validate expression types, storage operations and checked arithmetic first.
    slot_model.generate(effects)
    initial, steps, deltas, returns = {}, [], [], {}
    for method, row in sorted(effects["endpoints"].items()):
        if not row["reads"] and row["writes"] == fields:
            values = {}
            for item in effect_records.of(row):
                literal = isinstance(item, Set) and re.fullmatch(r"([0-9][0-9_]*)(?:u32|u64|u128)", item.value)
                require(literal and item.field not in values, "expected literal initialization")
                values[item.field] = int(literal[1].replace("_", ""))
            initial[method] = values
        else:
            steps.append(method)
            changes, selectors = _deltas(row)
            if selectors:
                returns[method] = selectors
            for arg in row["inputs"]:
                deltas.append({key: sign if name == arg else 0 for key, (name, sign) in changes.items()})
    require(initial and steps and deltas, "need initialization and updates")
    state = {k: dict(type=v["type"], storage=v["storage"]) for k, v in effects["fields"].items()}
    spec = dict(format=slot_invariants.FORMAT, state=state, initializers=list(initial), transitions=steps)
    if returns:
        spec["returns"] = returns
    terms = {k: {"storage": k} for k in fields}
    for a, b in combinations(fields, 2):
        if not any(d.get(a) for d in deltas) or not any(d.get(b) for d in deltas):
            continue
        both = {"add": [terms[a], terms[b]]}
        for total in fields:
            if total in (a, b):
                continue
            if (all(s[a] + s[b] == s[total] for s in initial.values()) and
                    all(d.get(a, 0) + d.get(b, 0) == d.get(total, 0) for d in deltas)):
                return dict(spec, predicate={"eq": [terms[total], both]})
        sums = {s[a] + s[b] for s in initial.values()}
        if len(sums) == 1 and all(d.get(a, 0) + d.get(b, 0) == 0 for d in deltas):
            return dict(spec, predicate={"eq": [both, sums.pop()]})
    for a, b in combinations(fields, 2):
        for low, high in ((a, b), (b, a)):
            change = [d.get(high, 0) - d.get(low, 0) for d in deltas]
            gap = min(s[high] - s[low] for s in initial.values())
            if gap >= 0 and min(change) >= 0 and any(d.get(low) or d.get(high) for d in deltas):
                lhs = {"add": [terms[low], gap]} if gap else terms[low]
                equal = max(change) == 0 and all(s[high] - s[low] == gap for s in initial.values())
                return dict(spec, predicate={"eq" if equal else "le": [lhs, terms[high]]})
    raise CheckError("no supported linear relationship")


def _numeric_proposal(effects):
    try:
        return _slot_spec(effects)
    except CheckError:
        pass
    for engine in (slot_relations, slot_inequalities, protocol_spreads):
        try:
            return engine.infer(effects)
        except CheckError:
            continue
    return protocol_orbits.infer(effects)


def _storage(abi, text, key):
    effects = storage_effects.extract(text, sorted(abi))
    require(effects["status"] == "supported", "incomplete effects")
    for name, row in effects["endpoints"].items():
        args = [(k, "address" if v == "Address" else v) for k, v in row["inputs"].items()]
        require(storage_effects.matches_output(row, abi[name]["outputs"]) and
                [(a["name"], a["type"]) for a in abi[name]["inputs"]] == args, "ABI drift")
    kinds = {v["type"] for v in effects["fields"].values()}
    if kinds <= UNSIGNED or kinds <= {"i32", "i64", "i128"}:
        proposal = _numeric_proposal(effects)
        spec = dict(proposal, id=key, postconditions=slot_relations.observations(effects))
        slot_invariants.check_effects(spec, effects)
        # A simple conservation law can hide independent equalities. Keep
        # the checked single law when the larger basis exceeds model limits.
        if "eq" in spec["predicate"] and len(effects["fields"]) > 2:
            try:
                basis = slot_relations.infer(effects)["predicate"]
                if "and" in basis:
                    combined = dict(spec, predicate=basis)
                    slot_invariants.check_effects(combined, effects)
                    return combined, effects
            except CheckError:
                return spec, effects
    else:
        spec = dict(_map_spec(effects), id=key)
        storage_invariants.check_effects(spec, effects)
    return spec, effects


def infer(scan, sources, selected=None):
    """Return conditional, independently checkable hybrid stateful candidates."""
    result = []
    scope = None if selected is None else set(selected)
    for package, project in sorted(scan["packages"].items()):
        if package not in sources:
            continue
        text = sources[package]
        methods = project["endpoints"]
        abi = {ep["name"]: ep["abi"] for ep in methods}
        if len(abi) != len(methods) or any(entry.get("name") != name for name, entry in abi.items()):
            continue
        targets = {name: package + "::" + name for name in sorted(abi)}
        pin = sha256(text.encode()).hexdigest()

        def emit(item, names, predicate, effects, description, assumptions):
            endpoints = [targets[n] for n in names]
            path = project.get("project", {}).get("source", package)
            spans = list(_spans(text))
            lines = {token: text.count("\n", 0, pos) + 1 for i, (token, pos, _) in enumerate(spans)
                     if i and spans[i - 1][0] == "fn" and token in names}
            anchors = ", ".join(f"{n}#L{lines[n]}" for n in names)
            result.append(dict(id=item["id"], kind="accounting", entrypoints=endpoints, description=description,
                               source="inferred", intent="inferred", locked=False, status="open", proof="open",
                               correspondence="open", citation=f"{path} {anchors} sha256={pin}",
                               assumptions=list(assumptions), predicate=predicate, stateful=item,
                               dependencies=dict(source_sha256=pin, effects_sha256=fingerprint(effects),
                                                 abi_sha256=fingerprint([abi[n] for n in names]))))

        for name, target in targets.items():
            if scope is not None and target not in scope:
                continue
            try:
                effects = transfer.derive(text, abi[name])
            except ERRORS:
                continue
            # derive checks the whole template, but its tokenizer erases
            # literal contents. Check the template's unique hook symbol too.
            tokens = method_parser(text, name).tokens
            spans = list(_spans(text))
            _, begin, end = spans[len(spans) - len(tokens) + tokens.index("<literal>")]
            if text[begin:end] != '"check"':
                continue
            item = dict(kind="transfer", package=package, endpoint=name, id=f"accounting-transfer-{target}")
            emit(item, [name], {"balance_conservation": effects["reads"]}, effects,
                 "Preserve the two balances' sum and leave unrelated balances unchanged.", transfer.ASSUMPTIONS)
        if scope is not None and not set(targets.values()) <= scope:
            continue
        key = f"accounting-storage-{package}"
        try:
            spec, effects = _storage(abi, text, key)
        except ERRORS:
            continue
        item = dict(kind="storage", package=package, id=key, specification=spec)
        description = ("Preserve the inferred linear relationship over reachable storage slots."
                       if spec["format"] == slot_invariants.FORMAT else
                       "Keep the stored total equal to the sum of all address balances.")
        if spec.get("returns"):
            description += " Check inferred return observations for " + ", ".join(spec["returns"]) + "."
        if spec.get("postconditions"):
            description += " Check the inferred state changes and returned values of each successful call."
        assumptions = list(ASSUMPTIONS)
        if spec["format"] != slot_invariants.FORMAT:
            assumptions.append("The map starts empty. Missing balances read as zero and addresses preserve equality.")
        emit(item, list(targets), spec["predicate"], effects, description, assumptions)
    return result
