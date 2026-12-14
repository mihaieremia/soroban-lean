"""Infer affine equalities in the checked slot language.

Compute the least affine subspace closed under the *unguarded* numeric
updates, using homogeneous coordinates and exact rational elimination.
Dropping the arithmetic guards overapproximates successful steps. Failed
steps stutter. These are candidate statements, never proof receipts. The
slot compiler checks induction again against its own guarded transitions.
"""
from fractions import Fraction
from math import gcd, lcm
import re

from . import effect_records, slot_invariants, slot_model
from .effect_records import Get, Let, Set
from .execution import require

_ONE = ("constant", None)


def _combine(left, right, sign):
    result = left.copy()
    for key, coefficient in right.items():
        result[key] = result.get(key, 0) + sign * coefficient
    return {k: v for k, v in result.items() if v}


def _expression(raw, bindings):
    """Expand only expressions already type-checked by slot_model.generate."""
    def atom(word):
        if word in bindings:
            return bindings[word]
        literal = re.fullmatch(r"([0-9][0-9_]*)(?:[ui](?:32|64|128))?", word)
        require(literal, "unsupported affine operand")
        return {_ONE: int(literal[1].replace("_", ""))}

    if raw.startswith("(") and raw.endswith(")"):
        raw = raw[1:-1]
    binary = (re.fullmatch(r"(\w+)\.checked_(add|sub)\((\w+)\)\.unwrap\(\)", raw)
              or re.fullmatch(r"(\w+)([+-])(\w+)", raw))
    if not binary:
        return atom(raw)
    return _combine(atom(binary[1]), atom(binary[3]), 1 if binary[2] in ("+", "add") else -1)


def _execute(fields, row):
    values = {k: {("pre", k): 1} for k in fields}
    bindings = {k: {("argument", k): 1} for k in row["inputs"]}
    for item in effect_records.of(row):
        if isinstance(item, Get):
            term = values[item.field]
            if item.bind is None:
                return values, [term]  # terminal direct get
            bindings[item.bind] = term
        elif isinstance(item, Let):
            bindings[item.bind] = _expression(item.value, bindings)
        else:
            require(isinstance(item, Set), "expected a numeric assignment")
            values[item.field] = _expression(item.value, bindings)
    return values, [_expression(v, bindings) for v in row.get("result_expressions", [])]


def _tree(op, terms):
    if not terms:
        return 0
    if len(terms) == 1:
        return terms[0]
    mid = len(terms) // 2
    return {op: [_tree(op, terms[:mid]), _tree(op, terms[mid:])]}


def _equation(coefficients):
    """Render a zero linear form without negative literals or Nat subtraction."""
    sides = [[], []]
    for key, n in coefficients.items():
        if not n:
            continue
        term = abs(n) if key == _ONE else {key[0]: key[1]}
        if key != _ONE and abs(n) != 1:
            term = {"scale": [abs(n), term]}
        sides[n < 0].append(term)
    return {"eq": [_tree("add", terms) for terms in sides]}


def observations(effects):
    """Constrain every post-state slot and every component of successful results."""
    slot_model.generate(effects)
    observed = {}
    for name, row in sorted(effects["endpoints"].items()):
        values, results = _execute(sorted(effects["fields"]), row)
        terms = [(("post", key), value) for key, value in values.items()]
        terms.extend((("result", i), value) for i, value in enumerate(results))
        observed[name] = _tree("and", [_equation(_combine({key: 1}, value, -1)) for key, value in terms])
    return observed


def _closure(initial, updates):
    """Span initializer images and argument directions, then close under each update."""
    basis = {}
    pending = []

    def insert(vector):
        v = list(map(Fraction, vector))
        for pivot, row in sorted(basis.items()):
            if v[pivot]:
                v = [x - v[pivot] * y for x, y in zip(v, row)]
        for i, component in enumerate(v):
            if component:
                basis[i] = [x / component for x in v]
                pending.append(basis[i])
                break

    for vector in initial:
        insert(vector)
    # Every independent direction is propagated once. At most n+1 insertions
    # succeed, even when a transition repeatedly doubles its input.
    while pending:
        vector = pending.pop()
        for update in updates:
            insert([sum(a * x for a, x in zip(row, vector)) for row in update])
    return basis


def _equalities(basis, size):
    """Integer primitive generators of the annihilator of the reachable span."""
    for free in range(size):
        if free in basis:
            continue
        v = [Fraction(int(i == free)) for i in range(size)]
        for pivot, row in sorted(basis.items(), reverse=True):
            v[pivot] = -sum(a * b for a, b in zip(row, v))
        denominator = lcm(*(x.denominator for x in v))
        integers = [int(x * denominator) for x in v]
        common = gcd(*integers)
        if next(n for n in integers[1:] if n) < 0:
            common = -common
        yield [x // common for x in integers[1:] + integers[:1]]


def infer(effects):
    """Return a slot specification without its caller-assigned proposal id."""
    slot_model.generate(effects)
    fields = sorted(effects["fields"])
    # Pivot the homogeneous coordinate first to isolate constant slots.
    keys = [_ONE] + [("pre", k) for k in fields]
    initializers, transitions, seeds, updates = [], [], [], []
    for name, row in sorted(effects["endpoints"].items()):
        state, _ = _execute(fields, row)
        for arg in row["inputs"]:
            seeds.append([0] + [v.get(("argument", arg), 0) for v in state.values()])
        if not row["reads"] and row["writes"] == fields:
            initializers.append(name)
            seeds.append([1] + [v.get(_ONE, 0) for v in state.values()])
        else:
            transitions.append(name)
            updates.append([[1] + [0] * len(fields)] +
                           [[v.get(key, 0) for key in keys] for v in state.values()])
    require(initializers and transitions, "expected complete initialization and at least one transition")
    basis = _closure(seeds, updates)
    equalities = list(_equalities(basis, len(keys)))
    # An isolated fixed slot should never be presented as cross-slot accounting.
    require(any(sum(bool(x) for x in eq[:-1]) >= 2 for eq in equalities),
            "no affine relationship between varying slots")
    storage = [("storage", k) for k in fields] + [_ONE]
    claims = [_equation(dict(zip(storage, eq))) for eq in equalities]
    state = {k: dict(type=v["type"], storage=v["storage"]) for k, v in effects["fields"].items()}
    return dict(format=slot_invariants.FORMAT, state=state, initializers=initializers,
                transitions=transitions, predicate=_tree("and", claims))
