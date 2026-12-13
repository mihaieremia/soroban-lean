"""Infer simultaneous upper and lower bounds on differences of storage slots.

An update may exchange the roles of the slots. Neither difference has to
be monotone. Compute the bounds of the whole family together, then send
the conjunction to the guarded slot compiler for independent induction.
"""
from itertools import permutations

from . import slot_invariants, slot_model, slot_relations
from .execution import require


def _bounds(fields, endpoints, initializers):
    """Solve B[a,b] >= B[x,y] + k when a' - b' = x - y + k.

    Both orientations are tracked. Drop the whole pair if the update
    has uncancelled inputs, unsupported coefficients or unbounded drift.
    No arithmetic guard is needed for this overapproximation.
    """
    pairs = list(permutations(fields, 2))
    bounds, edges, excluded = {}, {}, set()
    for name, row in sorted(endpoints.items()):
        state, _ = slot_relations._execute(fields, row)
        for pair in pairs:
            a, b = pair
            diff = slot_relations._combine(state[a], state[b], -1)
            offset = diff.pop(slot_relations._ONE, 0)
            if not diff:
                # Initializers and assignments that erase the old difference.
                bounds[pair] = max(bounds.get(pair, offset), offset)
                continue
            if name in initializers or len(diff) != 2 or set(diff.values()) != {-1, 1} or any(
                    kind != "pre" for kind, _ in diff):
                excluded.add(pair)
                continue
            source = tuple(key for _, key in sorted(diff, key=diff.get, reverse=True))
            edge = (source, pair)
            edges[edge] = max(edges.get(edge, offset), offset)

    # Every supported pair has a constant difference at each initializer.
    # Paths of length at most |pairs|-1 cover all finite maxima. Any
    # further improvement identifies a reachable positive cycle or a
    # descendant. Discard its reverse and every dependent claim as well.
    excluded.update(set(pairs) - bounds.keys())
    for _ in range(len(pairs) - 1):
        changed = False
        for (src, dst), k in edges.items():
            if src in excluded or dst in excluded:
                continue
            candidate = bounds[src] + k
            if candidate > bounds[dst]:
                bounds[dst] = candidate
                changed = True
        if not changed:
            break
    for (src, dst), k in edges.items():
        if src in excluded or dst in excluded:
            continue
        if bounds[src] + k > bounds[dst]:
            excluded.add(dst)
    while True:
        before = len(excluded)
        excluded.update({(b, a) for a, b in excluded})
        excluded.update(dst for src, dst in edges if src in excluded)
        if len(excluded) == before:
            break
    return {pair: bounds[pair] for pair in pairs if pair not in excluded}


def infer(effects):
    """Return a conditional proposal in the existing typed slot language."""
    slot_model.generate(effects)
    fields = sorted(effects["fields"])
    require(2 <= len(fields) <= 16, "expected two to sixteen numeric slots")
    endpoints = effects["endpoints"]
    initializers = [name for name, row in sorted(endpoints.items())
                    if not row["reads"] and row["writes"] == fields]
    transitions = sorted(endpoints.keys() - set(initializers))
    require(initializers and transitions, "expected initialization and updates")
    bounds = _bounds(fields, endpoints, set(initializers))
    require(any(bounds[a, b] + bounds[b, a] > 0 for a, b in bounds),
            "no bounded varying spread between slots")
    claims = []
    for (a, b), limit in bounds.items():
        # Move negative constants to the other side. The same formula
        # works over Nat and Int without truncated subtraction.
        terms = {("storage", a): 1, ("storage", b): -1, slot_relations._ONE: -limit}
        claims.append({"le": slot_relations._equation(terms)["eq"]})
    state = {k: dict(type=v["type"], storage=v["storage"]) for k, v in effects["fields"].items()}
    return dict(format=slot_invariants.FORMAT, state=state, initializers=initializers,
                transitions=transitions, predicate=slot_relations._tree("and", claims))
