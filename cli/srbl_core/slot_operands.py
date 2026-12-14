"""Cross-check ordered scalar dataflow in the source model and Charon LLBC.

The companion storage review checks method identity, receivers, keys, calls
and durability. This pass additionally compares every arithmetic input,
the value written at each site and the order of returned components.
"""
import json
import re

from . import effect_records
from .effect_records import Get, Let, Set
from .execution import CheckError, require
from .storage_effects import result_types
from .storage_review import _index, _path, _place, _straight, STORE, ENV, DURABILITY, UNWRAP


def _source(method, fields):
    trace = []
    locals_ = {k: ("arg", k) for k in method["inputs"]}

    def atom(word):
        if word in locals_:
            return locals_[word]
        m = re.fullmatch(r"([0-9][0-9_]*)(?:[ui](?:32|64|128))?", word)
        require(m, "unknown scalar operand")
        return ("literal", int(m[1].replace("_", "")))

    def expression(text):
        if text.startswith("(") and text.endswith(")"):
            text = text[1:-1]
        op = re.fullmatch(r"(\w+)([+-])(\w+)", text)
        checked = re.fullmatch(r"(\w+)\.checked_(add|sub)\((\w+)\)\.unwrap\(\)", text)
        if not (op or checked):
            return atom(text)
        parts = op or checked
        kind = {"+": "add", "-": "sub"}.get(parts[2], "checked_" + parts[2])
        trace.append((kind, atom(parts[1]), atom(parts[3])))
        return ("site", len(trace))

    direct = None
    for item in effect_records.of(method):
        if isinstance(item, Get):
            trace.append(("get", fields[item.field]["key"]))
            result = ("site", len(trace))
            if item.bind is not None:
                locals_[item.bind] = result
            else:
                direct = result
        elif isinstance(item, Let):
            locals_[item.bind] = expression(item.value)
        else:
            require(isinstance(item, Set), "unexpected slot operation")
            trace.append(("set", fields[item.field]["key"], expression(item.value)))
    returns = [expression(x) for x in method.get("result_expressions", [])]
    if direct:
        returns.append(direct)
    return trace, returns


def _integer(value):
    kind = value["Value"][1][0]["Integer"]
    _, literal = kind.get("Unsigned") or kind["Signed"]
    return ("literal", int(literal))


def _native(data, origin, method):
    functions = _index(data["fun_decls"])
    globals_ = _index(data["global_decls"])
    types = _index(data["type_decls"])
    body = functions[origin["llbc_id"]]["body"]["Structured"]
    meta = body["locals"]
    params = meta["locals"][1:meta["arg_count"] + 1]
    require([p["name"] for p in params] == [method["env"], *method["inputs"]],
            "LLBC parameter order differs from storage model")
    locals_ = {p["index"]: ("arg", p["name"]) for p in params}
    trace = []

    def place(node):
        value = _place(node, locals_, globals_, functions, types)
        require(value is not None, "unresolved numeric dataflow")
        if isinstance(value, str):
            lit = re.fullmatch(r"([0-9]+)[ui](?:32|64|128)", value)
            if lit:
                return ("literal", int(lit[1]))
        return value

    def operand(node):
        if "Const" in node:
            return _integer(node["Const"])
        if "Copy" in node:
            return place(node["Copy"][0])
        return place(node.get("Move") or node["Read"])

    for tag, node in _straight(body["body"]):
        if tag == "Assign":
            dest, rhs = node
            if "Use" in rhs:
                term = operand(rhs["Use"][0])
            elif "Ref" in rhs:
                term = place(rhs["Ref"]["place"])
            elif "BinaryOp" in rhs:
                operator, left, right = rhs["BinaryOp"]
                ((kind, mode),) = operator.items()
                require(kind in ("Add", "Sub") and mode == "Panic", "unexpected arithmetic")
                trace.append((kind.lower(), operand(left), operand(right)))
                term = ("site", len(trace))
            else:
                adt, values = rhs["Aggregate"]
                require(adt["Adt"][0]["builtin"] == "Tuple", "unexpected scalar aggregate")
                term = ("tuple", [operand(v) for v in values])
        else:
            dest = node["dest"]
            call = node["call"]
            path = _path(functions[call["func"]["Regular"]["kind"]["Fun"]])
            args = [operand(a) for a in call["args"]]
            if path in DURABILITY or path == ENV:
                term = path
            elif path == UNWRAP:
                term = args[0]
            elif path == STORE + "set":
                trace.append(("set", args[1], args[2]))
                term = ("tuple", [])
            else:
                if path == STORE + "get":
                    trace.append(("get", args[1]))
                else:
                    require(path in ("core::num::checked_add", "core::num::checked_sub"),
                            "unsupported scalar call")
                    trace.append((path.split("::")[-1], *args))
                term = ("site", len(trace))
        locals_[dest["kind"]["Local"]] = term
    ret = locals_[0]
    return trace, ret[1] if ret[0] == "tuple" else [ret]


def review(llbc, origin, method, fields):
    try:
        actual = _native(json.loads(llbc.read_bytes())["translated"], origin, method)
        expected = _source(method, fields)
        require(len(expected[1]) == len(result_types(method["output"])), "unexpected return arity")
        require(actual == expected, f"{origin['rust']}: scalar expression or returned operands differ")
        return dict(status="matched", operations=actual[0], returns=actual[1], correspondence="open")
    except (KeyError, IndexError, ValueError, TypeError, AttributeError) as error:
        raise CheckError(f"unrecognized scalar dataflow: {error}") from error
