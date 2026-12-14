"""Exhaustive projection of Bool-guarded writer paths in structured LLBC."""
from itertools import product

from .storage_transition import require

BOOL = {"Untagged": {"Scalar": "Bool"}}


def alternatives(guards):
    require(len(guards) <= 6, "boolean path expansion exceeds 64 valuations")
    return product((False, True), repeat=len(guards))


def branch(switch, local, flags):
    data = switch["data"]
    operand = data["scrutinee"]["Value"]
    place = operand["Move"] if "Move" in operand else operand["Copy"][0]
    index = place["kind"]["Local"]
    ty, slot = local.pop(index) if "Move" in operand else local[index]
    require(place["ty"] == BOOL and ty == "bool" and slot in flags, "unresolved boolean guard")
    arms = switch["branches"]
    choices = {}
    for test, target in data["branches"]:
        literal, shape = test["Untagged"]
        val = literal["Bool"]
        require(shape == BOOL and type(val) is bool and val not in choices, "ambiguous boolean test")
        choices[val] = target
    for val in (False, True):
        choices.setdefault(val, data["fallback"])
    require(all(type(i) is int for i in choices.values()) and
            set(choices.values()) == set(range(len(arms))), "uncovered boolean arm")
    selected = choices[flags[slot]]
    return arms[selected]["statements"], dict(input=slot, branch=selected)


def run(scope, fn, arguments):
    body = fn["body"]["Structured"]
    require(fn["item_meta"]["is_local"] and body["locals"]["arg_count"] == len(arguments),
            "unsupported function signature")
    local = dict(enumerate(arguments, 1))
    pending = list(reversed(body["body"]["statements"]))
    while pending:
        stmt = pending.pop()
        scope.remaining -= 1
        require(scope.remaining >= 0, "transition expansion limit reached")
        op = stmt["kind"]
        if op == "Return":
            require(not pending, "unresolved control after return")
            return local[0]
        require(isinstance(op, dict) and len(op) == 1, "unsupported control flow")
        if "Switch" in op:
            ops, choice = branch(op["Switch"], local, scope.flags)
            scope.decisions.append(dict(statement=stmt["id"], callers=list(scope.frames), **choice))
            pending.extend(reversed(ops))
        elif "StorageLive" in op or "StorageDead" in op:
            local.pop(next(iter(op.values())), None)
        elif "Borrowck" in op and "FakeRead" in op["Borrowck"]:
            continue
        elif "Assign" in op:
            dst, expr = op["Assign"]
            local[dst["kind"]["Local"]] = scope.rhs(expr, local)
        elif "Call" in op:
            c = op["Call"]
            local[c["dest"]["kind"]["Local"]] = scope.call(c, local, stmt)
        else:
            require(False, f"statement {stmt['id']}: unsupported {next(iter(op))}")
    raise ValueError("missing return after boolean selection")


def pair_term(value):
    if isinstance(value, list):
        return "[" + ", ".join(f"(a{i}, a{j})" for i, j in value) + "]"
    guards = value["guards"]
    paths = value["paths"]
    require([p["flags"] for p in paths] == [list(v) for v in alternatives(guards)], "incomplete writer paths")

    def build(offset, rows):
        if offset == len(guards):
            return pair_term(rows[0]["pairs"])
        half = len(rows) // 2
        yes, no = build(offset + 1, rows[half:]), build(offset + 1, rows[:half])
        return f"(if a{guards[offset]} then {yes} else {no})"
    return build(0, paths)
