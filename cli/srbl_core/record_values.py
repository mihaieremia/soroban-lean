"""Typed scalar record construction in straight-line Charon bodies."""
from .storage_transition import identifier, require

TYPES = {"u32", "u64", "u128", "i32", "i64", "i128"}


def limits(ty):
    require(ty in TYPES, "unsupported record integer")
    bits = int(ty[1:])
    if ty.startswith("u"):
        return 0, 2**bits - 1
    return -(2**(bits - 1)), 2**(bits - 1) - 1


def cast(scope, unary, local):
    op, operand = unary
    place = operand["Move"]
    kind, index = local[place["kind"]["Local"]]
    require(kind == "input" and scope.inputs[index] == place["ty"], "expected direct cast input")
    src = scope.value_type(place["ty"])
    dst = scope.value_type({"Untagged": op["Cast"]})
    require(src in ("u32", "u64") and dst in ("u64", "i128", "u128") and
            limits(src)[1] < limits(dst)[1], "expected lossless widening")
    return "widen", dict(index=index, source=src, type=dst)


def field(scope, decl, operand, local):
    ty = scope.value_type(decl["ty"])
    low, high = limits(ty)
    name = identifier(decl["name"])
    require(not decl["is_positional"], "expected named record field")
    if "Const" in operand:
        raw, declared = operand["Const"]["Untagged"]
        sign = "Signed" if ty.startswith("i") else "Unsigned"
        bits, literal = raw["Integer"][sign]
        value = int(literal)
        require(declared == decl["ty"] and bits == ty.upper() and low <= value <= high, "invalid field literal")
        return dict(name=name, type=ty, literal=value)
    place = operand["Move"]
    require(place["ty"] == decl["ty"], "different record field type")
    kind, value = local[place["kind"]["Local"]]
    if kind == "widen":
        require(value["type"] == ty, "different cast destination")
        return dict(value, name=name)
    require(kind == "input" and scope.inputs[value] == decl["ty"], "unsupported record field expression")
    return dict(name=name, type=ty, index=value, source=ty)


def aggregate(scope, ty, fields, local):
    decls = scope.decl("type", ty["id"])["kind"]["Struct"]
    require(len(decls) == len(fields), "different record arity")
    record = {"Untagged": {"Adt": ty}}
    require(scope.ty(record).startswith(scope.data["crate_name"] + "::"), "expected local record")
    return "record", (record, [field(scope, d, x, local) for d, x in zip(decls, fields)])


def expression(f, prefix):
    ty = f["type"]
    if "literal" in f:
        return str(f["literal"] % (2**128) if ty.endswith("128") else f["literal"])
    arg = f"{prefix}{f['index']}"
    if ty == f["source"]:
        return arg
    constructor = "UInt64.ofNat" if ty == "u64" else "BitVec.ofNat 128"
    return f"{constructor} {arg}.toNat"


def render(model, prefix="a"):
    if "record_fields" not in model:
        return f"{prefix}{model['value_slot']}"
    fields = ", ".join(f"f_{identifier(f['name'])} := {expression(f, prefix)}" for f in model["record_fields"])
    return f"({{ {fields} }} : T_{identifier(model['value_type'])})"


def sufficient(writer, expression):
    """Select a proof attempt. Only replayed Lean theorems count as evidence."""
    fields = {f["name"]: f for f in writer.get("record_fields", [])}
    if not fields:
        return False

    def entails(expr):
        if not isinstance(expr, dict) or len(expr) != 1:
            return False
        op, parts = next(iter(expr.items()))
        if op == "and":
            return all(entails(part) for part in parts)
        if op not in ("ge", "gt", "le", "lt", "eq", "ne"):
            return False
        left, n = parts
        if not isinstance(left, dict) or "field" not in left or type(n) is not int:
            return False
        f = fields.get(left["field"]["field"])
        if not f:
            return False
        if "literal" in f:
            lo = hi = f["literal"]
        elif f["source"] in ("u32", "u64"):
            lo, hi = limits(f["source"])
        else:
            return False
        return {"ge": lo >= n, "gt": lo > n, "le": hi <= n, "lt": hi < n,
                "eq": lo == hi == n, "ne": n < lo or hi < n}[op]

    return entails(expression)
