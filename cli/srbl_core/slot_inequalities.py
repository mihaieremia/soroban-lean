"""Infer inductive bounds on affine combinations of typed storage slots.

Search for c, k with c · state >= k initially and c · (next - state) >= 0
on every successful update. All coordinates, including the offset k, use
exact integers. Drop overflow and subtraction guards during inference.
This is conservative because checked arithmetic agrees with mathematical
arithmetic on success, and failed transactions stutter. Lean checks the
proposed statements again against the guarded transition model.
"""

from math import gcd

from . import slot_invariants, slot_model, slot_relations
from .execution import require


def _dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def _primitive(v):
    divisor = gcd(*v)
    return tuple(x // divisor for x in v) if divisor else v


def _project(x, normal, direction):
    """Move along direction until normal · x vanishes, keeping orientation."""
    a, b = _dot(normal, direction), _dot(normal, x)
    return _primitive(tuple(a * u - b * v for u, v in zip(x, direction)))


def _rays(size, constraints):
    """Incremental double description, retaining the lineality space separately.

    Start with all of R^size. A cutting plane that crosses a line removes
    one free direction. Otherwise keep the nonnegative rays and intersect
    each crossing edge with the plane. Two distinct rays span an edge iff
    their common tight constraints contain no third ray in the quotient
    by the lines. A resource limit rejects the whole proposal.
    """
    lines = [tuple(int(i == j) for j in range(size)) for i in range(size)]
    rays = []
    previous = []
    for normal in sorted({_primitive(row) for row in constraints if any(row)}):
        pivot = next((v for v in lines if _dot(normal, v)), None)
        if pivot is not None:
            lines.remove(pivot)
            if _dot(normal, pivot) < 0:
                pivot = tuple(-x for x in pivot)
            lines = [_project(v, normal, pivot) for v in lines]
            rays = [_project(v, normal, pivot) for v in rays] + [pivot]
        else:
            positive, negative, zero = [], [], []
            for v in rays:
                value = _dot(normal, v)
                (positive if value > 0 else negative if value < 0 else zero).append(v)
            kept = positive + zero
            if positive and negative:
                tight = [sum(1 << i for i, h in enumerate(previous) if _dot(h, v) == 0)
                         for v in rays]
                masks = dict(zip(rays, tight))
                for u in positive:
                    for v in negative:
                        common = masks[u] & masks[v]
                        if any(common & mask == common for w, mask in masks.items() if w != u and w != v):
                            continue
                        kept.append(_project(v, normal, u))
                        require(len(kept) <= 256, "slot inequality cone exceeds ray budget")
            rays = kept
        previous.append(normal)
    return sorted(rays)


def infer(effects):
    """Return a conditional slot proposal without an id, or fail closed."""
    slot_model.generate(effects)
    fields = sorted(effects["fields"])
    require(2 <= len(fields) <= 32, "expected two to thirty-two numeric slots")
    signed = slot_model.domain(effects["fields"]) == "Int"
    initializers, transitions, constraints = [], [], set()

    def variable(column):
        # A signed variable may have either sign, so its coefficient must vanish.
        constraints.add(column)
        if signed:
            constraints.add(tuple(-x for x in column))

    for name, row in sorted(effects["endpoints"].items()):
        state, _ = slot_relations._execute(fields, row)
        init = not row["reads"] and row["writes"] == fields
        if init:
            initializers.append(name)
        else:
            transitions.append(name)
            for field in fields:
                variable(tuple(state[k].get(("pre", field), 0) - int(field == k) for k in fields) + (0,))
        for arg in row["inputs"]:
            variable(tuple(state[k].get(("argument", arg), 0) for k in fields) + (0,))
        # Initializer constants bound the common offset. Transition offsets
        # cancel between the pre- and post-state sides of the comparison.
        constants = tuple(state[k].get(slot_relations._ONE, 0) for k in fields)
        constraints.add(constants + (-int(init),))

    require(initializers and transitions, "expected complete initialization and at least one transition")
    storage = [("storage", k) for k in fields] + [slot_relations._ONE]
    claims = []
    for ray in _rays(len(storage), constraints):
        coefficients, offset = ray[:-1], ray[-1]
        if sum(bool(c) for c in coefficients) < 2:
            continue
        if not signed and min(coefficients) >= 0 and offset <= 0:
            continue  # follows directly from nonnegative slot types
        # Transform k - c · state <= 0 into a sum on each side.
        terms = tuple(-x for x in coefficients) + (offset,)
        sides = slot_relations._equation(dict(zip(storage, terms)))["eq"]
        claims.append({"le": sides})
    require(claims, "no inductive cross-slot lower or upper bound found")
    state = {k: dict(type=v["type"], storage=v["storage"]) for k, v in effects["fields"].items()}
    return dict(format=slot_invariants.FORMAT, state=state, initializers=initializers,
                transitions=transitions, predicate=slot_relations._tree("and", claims))
