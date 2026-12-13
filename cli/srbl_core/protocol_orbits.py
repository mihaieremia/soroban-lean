"""Find bounded affine combinations by closing their pullbacks under every update."""
from . import slot_model, slot_relations, slot_invariants
from .execution import require


def _orbit(seed, actions, initial):
    """Enumerate c·state + k after all finite compositions, backwards.

    A finite closed set with no uncancelled inputs yields an inductive
    conjunction. Every form must satisfy the same interval on every reset.
    Abandon the entire candidate if its closure exceeds the search budget.
    """
    seen = {(seed, 0)}
    todo = list(seen)
    values = []
    while todo:
        coefficients, offset = todo.pop()
        for name, state in actions.items():
            term = {slot_relations._ONE: offset}
            for c, value in zip(coefficients, state.values()):
                if c:
                    term = slot_relations._combine(term, value, c)
            constant = term.pop(slot_relations._ONE, 0)
            if any(key[0] != "pre" for key in term):
                return None
            if name in initial or not term:
                if term:
                    return None
                values.append(constant)
                continue
            next_form = tuple(term.get(("pre", key), 0) for key in state), constant
            if next_form not in seen:
                if len(seen) >= 64:
                    return None
                seen.add(next_form)
                todo.append(next_form)
    if not values or min(values) == max(values):
        return None
    return sorted(seen), min(values), max(values)


def infer(effects):
    slot_model.generate(effects)
    fields = sorted(effects["fields"])
    require(2 <= len(fields) <= 16, "expected two to sixteen numeric slots")
    actions, initial, directions = {}, [], [[1] + [0] * len(fields)]
    for name, row in sorted(effects["endpoints"].items()):
        state, _ = slot_relations._execute(fields, row)
        actions[name] = state
        if not row["reads"] and row["writes"] == fields:
            initial.append(name)
        for arg in row["inputs"]:
            directions.append([0] + [value.get(("argument", arg), 0) for value in state.values()])
    transitions = sorted(actions.keys() - set(initial))
    require(initial and transitions, "expected initialization and updates")
    # Relations orthogonal to every argument direction can remain bounded
    # even when individual slots and their pairwise differences grow.
    basis = slot_relations._closure(directions, [])
    keys = [("storage", key) for key in fields] + [slot_relations._ONE]
    for vector in slot_relations._equalities(basis, len(keys)):
        seed = tuple(vector[:-1])
        if sum(bool(x) for x in seed) < 2:
            continue
        result = _orbit(seed, actions, initial)
        if result is None:
            continue
        forms, low, high = result
        bounds = {}
        for coeffs, offset in forms:
            for sign, value in ((1, high), (-1, low)):
                direction = tuple(sign * x for x in coeffs)
                bound = sign * (value - offset)
                bounds[direction] = min(bounds.get(direction, bound), bound)
        claims = [{"le": slot_relations._equation(dict(zip(keys, v + (-b,))))["eq"]}
                  for v, b in sorted(bounds.items())]
        state = {k: dict(type=v["type"], storage=v["storage"]) for k, v in effects["fields"].items()}
        return dict(format=slot_invariants.FORMAT, state=state, initializers=initial,
                    transitions=transitions, predicate=slot_relations._tree("and", claims))
    require(False, "no finite varying affine orbit")
