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
    if kind in ("widen", "computed"):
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
    if "binary" in f:
        return f"BitVec.ofInt 128 {integer_term(f, prefix)}"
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


def _combine(left, right, factor):
    """Add a scaled affine form, keeping a single coefficient per Rust input."""
    constant, terms = left
    other, extra = right
    result = terms.copy()
    for key, coefficient in extra.items():
        result[key] = result.get(key, 0) + factor * coefficient
        if not result[key]:
            del result[key]
    return constant + factor * other, result


def _range(form):
    lo, terms = form
    hi = lo
    for (_, low, high), coefficient in terms.items():
        if coefficient < 0:
            low, high = high, low
        lo += coefficient * low
        hi += coefficient * high
    return lo, hi


def _affine(expr, fields, products):
    if type(expr) is int:
        return expr, {}
    if not isinstance(expr, dict) or len(expr) != 1:
        return None
    op, parts = next(iter(expr.items()))
    if op == "field":
        f = fields.get(parts["field"])
        if not f:
            return None
        if "literal" in f:
            return f["literal"], {}
        if "binary" in f:
            return 0, {(("computed", f["name"]), f["lower"], f["upper"]): 1}
        return 0, {(f["index"], *limits(f["source"])): 1}
    if op not in ("add", "sub", "mul"):
        return None
    left, right = (_affine(item, fields, products) for item in parts)
    if left is None or right is None:
        return None
    if op == "mul":
        # Lean's omega supports numeral coefficients, not arbitrary products.
        if type(parts[0]) is int:
            return _combine((0, {}), right, parts[0])
        if type(parts[1]) is int:
            return _combine((0, {}), left, parts[1])
        # Bound inner products first. Each product is a new atom for omega.
        x, y = _range(left), _range(right)
        corners = [a * b for a in x for b in y]
        interval = min(corners), max(corners)
        products.append((parts, x, y, interval))
        return 0, {(("product", len(products)), *interval): 1}
    return _combine(left, right, 1 if op == "add" else -1)


def numeric_fields(writer, schema):
    fields = {f["name"]: f for f in writer.get("record_fields", [])}
    if not fields and "value_slot" in writer and writer["operation"] == "set":
        # Each component of a record argument is an independent variable.
        for record in schema["types"]:
            if record["kind"] == "struct" and record["name"] == writer["value_type"]:
                fields = {f["name"]: dict(index=f["name"], source=f["type"]) for f in record["fields"]
                          if isinstance(f["type"], str) and f["type"] in TYPES}
    return fields


def sufficient(writer, expression, schema, products=None):
    """Select a proof attempt. Only replayed Lean theorems count as evidence."""
    products = [] if products is None else products
    fields = numeric_fields(writer, schema)
    if not fields:
        return False

    def entails(expr, positive=True):
        if type(expr) is bool:
            return expr == positive
        if not isinstance(expr, dict) or len(expr) != 1:
            return False
        op, parts = next(iter(expr.items()))
        if op == "not":
            return entails(parts, not positive)
        if op in ("and", "or"):
            combine = all if (op == "and") == positive else any
            return combine(entails(part, positive) for part in parts)
        if op == "implies":
            combine = any if positive else all
            return combine((entails(parts[0], not positive), entails(parts[1], positive)))
        opposite = {"ge": "lt", "gt": "le", "le": "gt", "lt": "ge", "eq": "ne", "ne": "eq"}
        if op not in opposite:
            return False
        left, right = (_affine(item, fields, products) for item in parts)
        if left is None or right is None:
            return False
        lo, hi = _range(_combine(left, right, -1))
        return {"ge": lo >= 0, "gt": lo > 0, "le": hi <= 0, "lt": hi < 0,
                "eq": lo == hi == 0, "ne": 0 < lo or hi < 0}[op if positive else opposite[op]]

    return entails(expression)


def binary(scope, expr, local):
    mode, left, right = expr
    require(isinstance(mode, dict) and len(mode) == 1, "expected checked integer operation")
    op, behavior = next(iter(mode.items()))
    require(op in ("Add", "Sub", "Mul") and behavior == "Panic", "unsupported arithmetic mode")
    operands = []
    for arg in (left, right):
        place = arg["Copy"][0] if "Copy" in arg else arg["Move"]
        kind, value = local[place["kind"]["Local"]]
        require(kind == "widen" and value["type"] == scope.value_type(place["ty"]) == "i128",
                "expected widened i128 operands")
        operands.append(value)
    a, b = [limits(x["source"])[1] for x in operands]
    lo, hi = {"Add": (0, a+b), "Sub": (-b, a), "Mul": (0, a*b)}[op]
    require(-(2**127) <= lo and hi < 2**127, "possible checked i128 overflow")
    result = dict(type="i128", binary=op, operands=operands, lower=lo, upper=hi)
    scope.computations.append(result)
    return "computed", result


def integer_term(field, prefix):
    x, y = [f"({prefix}{v['index']}.toNat : Int)" for v in field["operands"]]
    sign = {"Add": "+", "Sub": "-", "Mul": "*"}[field["binary"]]
    return f"({x} {sign} {y})"


def arithmetic_bounds(field, prefix, j):
    term = integer_term(field, prefix)
    lo, hi = field["lower"], field["upper"]
    if field["binary"] == "Mul":
        x, y = field["operands"]
        a, b = limits(x["source"])[1], limits(y["source"])[1]
        return (f"  have range{j} := SorobanLean.SDK.RecordBounds.product "
                f"({prefix}{x['index']}.toNat : Int) ({prefix}{y['index']}.toNat : Int) "
                f"0 {a} 0 {b} {lo} {hi} (by omega) (by omega) (by decide +kernel)")
    return f"  have range{j} : ({lo} : Int) ≤ {term} ∧ {term} ≤ {hi} := by omega"
