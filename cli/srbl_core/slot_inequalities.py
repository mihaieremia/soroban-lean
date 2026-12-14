"""Infer inductive bounds on affine combinations of typed storage slots.

Search for c, k with c · state >= k initially and c · (next - state) >= 0
on every successful update. All coordinates, including the offset k, use
exact integers. First drop all arithmetic guards. If that produces no
cross-slot claim, restrict the input cone using unsigned nonnegativity
or both fixed-width signed bounds at each successful operation.
This is conservative because checked arithmetic agrees with mathematical
arithmetic on success, and failed transactions stutter. Lean checks the
proposed statements again against the guarded transition model.
"""

from math import gcd

from . import effect_records, slot_invariants, slot_model, slot_relations
from .effect_records import Get, Let, Set
from .execution import require
from .storage_effects import result_types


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


def _limit(kind):
    return 1 << (int(kind[1:]) - 1)


def _signed_columns(fields, row, keys, columns, observations, types):
    """Enumerate vertices of the signed success polytope using exact integers.

    The step compiler does not check the old value of a slot overwritten
    without reading it. Its coefficient must vanish even on a signed step.
    Keep those free directions separate from the bounded coordinates.
    """
    guards, free = set(), []
    one = slot_relations._ONE
    active = {one}
    bounds = list(zip(observations, types, strict=True))
    for key, column in zip(keys[:-1], columns[:-1]):
        source, name = key
        if source == "pre":
            if name in row["writes"] and name not in row["reads"]:
                free.extend([column, tuple(-x for x in column)])
                continue
            kind = fields[name]["type"]
        else:
            kind = row["inputs"][name]
        bounds.append(({key: 1}, kind))
        if any(column):
            active.add(key)
    # Omit uncontributing inputs and frame slots to avoid enumerating
    # exponentially many copies of the same projected vertex.
    for form in observations:
        active.update(form)
    coords = [key for key in keys if key in active]
    require(len(coords) <= 64, "guarded slot input cone exceeds dimension budget")
    guards.add(tuple(int(k == one) for k in coords))
    for form, kind in bounds:
        limit = _limit(kind)
        terms = tuple(form.get(k, 0) for k in coords[:-1])
        offset = form.get(one, 0)
        guards.add(terms + (limit + offset,))
        guards.add(tuple(-x for x in terms) + (limit - 1 - offset,))
    rays = _rays(len(coords), guards)
    require(any(ray[-1] for ray in rays), "infeasible signed arithmetic guards")
    projected = [column for key, column in zip(keys, columns) if key in active]
    return free + [tuple(_dot(ray, row) for row in zip(*projected)) for ray in rays]


def _guarded_columns(fields, row, keys, columns, signed):
    """Check each coefficient inequality on the rays of the successful input cone.

    Homogenize constants with a final nonnegative coordinate. Rays with
    final coordinate zero constrain the recession directions. Every successful
    call has final coordinate one, even for an initializer with no inputs.
    """
    # The slot model forbids rebinding. Reuse its validated expressions as
    # extra observations so intermediate and overwritten values aren't lost.
    # An unbound terminal get ends execution early and adds no numeric check.
    effects = [item for item in effect_records.of(row) if not (isinstance(item, Get) and item.bind is None)]
    values = [item.value for item in effects if isinstance(item, (Let, Set))]
    values.extend(row.get("result_expressions", []))
    _, observations = slot_relations._execute(fields, dict(row, effects=effects, result_expressions=values))
    if signed:
        types = [fields[item.field]["type"] if isinstance(item, Set) else row["local_types"][item.bind]
                 for item in effects if isinstance(item, (Let, Set))]
        types.extend(result_types(row["output"])[:len(row.get("result_expressions", []))])
        return _signed_columns(fields, row, keys, columns, observations, types)
    guards = {tuple(form.get(k, 0) for k in keys) for form in observations if any(x < 0 for x in form.values())}
    if not guards:
        return columns
    size = len(keys)
    require(size <= 64, "guarded slot input cone exceeds dimension budget")
    guards.update(tuple(int(i == j) for j in range(size)) for i in range(size))
    rays = _rays(size, guards)
    require(any(ray[-1] for ray in rays), "infeasible unsigned subtraction guards")
    return [tuple(_dot(ray, row) for row in zip(*columns)) for ray in rays]


def _claims(effects, fields, signed, initializers, guarded):
    constraints = set()
    for name, row in sorted(effects["endpoints"].items()):
        state, _ = slot_relations._execute(fields, row)
        init = name in initializers
        keys = [] if init else [("pre", field) for field in fields]
        keys.extend(("argument", arg) for arg in row["inputs"])
        columns = [tuple(state[k].get(key, 0) - int(key == ("pre", k)) for k in fields) + (0,)
                   for key in keys]
        if signed and not guarded:
            # Signed variables may have either sign, so their coefficients must vanish.
            constraints.update(tuple(-x for x in column) for column in columns)
        keys.append(slot_relations._ONE)
        constants = tuple(state[k].get(slot_relations._ONE, 0) for k in fields)
        columns.append(constants + (-int(init),))
        constraints.update(_guarded_columns(effects["fields"], row, keys, columns, signed) if guarded else columns)

    storage = [("storage", k) for k in fields] + [slot_relations._ONE]
    claims = []
    for ray in _rays(len(storage), constraints):
        coefficients, offset = ray[:-1], ray[-1]
        if sum(bool(c) for c in coefficients) < 2:
            continue
        if signed:
            # Exclude tautologies implied by the field widths alone.
            limits = [_limit(effects["fields"][k]["type"]) for k in fields]
            if offset <= sum(c * (-n if c > 0 else n - 1) for c, n in zip(coefficients, limits)):
                continue
        if not signed and min(coefficients) >= 0 and offset <= 0:
            continue  # follows directly from nonnegative slot types
        # Transform k - c · state <= 0 into a sum on each side.
        terms = tuple(-x for x in coefficients) + (offset,)
        sides = slot_relations._equation(dict(zip(storage, terms)))["eq"]
        claims.append({"le": sides})
    return claims


def infer(effects):
    """Return a conditional slot proposal without an id, or fail closed."""
    slot_model.generate(effects)
    fields = sorted(effects["fields"])
    require(2 <= len(fields) <= 32, "expected two to thirty-two numeric slots")
    signed = slot_model.domain(effects["fields"]) == "Int"
    initializers, transitions = [], []
    for name, row in sorted(effects["endpoints"].items()):
        if not row["reads"] and row["writes"] == fields:
            initializers.append(name)
        else:
            transitions.append(name)
    require(initializers and transitions, "expected complete initialization and at least one transition")
    claims = _claims(effects, fields, signed, initializers, guarded=False)
    if not claims:
        claims = _claims(effects, fields, signed, initializers, guarded=True)
    require(claims, "no inductive cross-slot lower or upper bound found")
    state = {k: dict(type=v["type"], storage=v["storage"]) for k, v in effects["fields"].items()}
    return dict(format=slot_invariants.FORMAT, state=state, initializers=initializers,
                transitions=transitions, predicate=slot_relations._tree("and", claims))
