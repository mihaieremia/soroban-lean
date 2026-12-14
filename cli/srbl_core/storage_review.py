"""Cross-check straight-line storage effects against pinned Charon LLBC.

Accept one env.storage() binding with one durability, local fieldless enum
keys, explicit calls and promoted integer initializers. The caller checks
arithmetic operators separately and compares numeric slot operands via
slot_operands. Other operand flows,
destructors, key serialization and host behavior remain assumptions.
"""
import json
import re

from . import effect_records
from .effect_records import Get, Let, MapSet, Set
from .execution import CheckError, require

ENV = "soroban_sdk::env::storage"
STORE = "soroban_sdk::storage::"
MAP = "soroban_sdk::map::"
UNWRAP = "core::option::unwrap"
DURABILITY = {STORE + name for name in ("persistent", "instance", "temporary")}


def _index(decls):
    result = {}
    for d in filter(None, decls):
        require(d["def_id"] not in result, "duplicate LLBC identifier")
        result[d["def_id"]] = d
    return result


def _path(decl):
    return "::".join(p["Ident"][0] for p in decl["item_meta"]["name"] if "Ident" in p)


def _straight(block, cleanup=False):
    statements = [s["kind"] for s in block["statements"]]
    require(statements and (statements[-1] in ("UnwindTerminate", "UnwindResume") if cleanup
                            else statements[-1] == "Return"), "unexpected LLBC terminator")
    for kind in statements[:-1]:
        require(isinstance(kind, dict) and len(kind) == 1, "unexpected LLBC control flow")
        (tag, node), = kind.items()
        if tag in ("StorageLive", "StorageDead", "Borrowck"):
            continue
        require(tag == "Drop" or (not cleanup and tag in ("Assign", "Call")),
                f"unsupported LLBC control flow {tag}")
        if tag in ("Call", "Drop") and node.get("on_unwind"):
            list(_straight(node["on_unwind"], cleanup=True))
        if tag != "Drop":
            yield tag, node


def _promoted(glob, functions, types):
    """Recognize only the promoted &Enum::Variant or &integer constructor."""
    require(glob["global_kind"] == "AnonConst", "expected promoted key or literal")
    target, args = glob["value"]["Value"][1][0]["Call"]
    body = functions[target["kind"]["Fun"]]["body"]["Structured"]["body"]
    steps = list(_straight(body))
    require(not args and [tag for tag, _ in steps] == ["Assign", "Assign"], "unexpected promoted body")
    (_, (local, init)), (_, (ret, borrow)) = steps
    require(ret["kind"] == {"Local": 0} and borrow["Ref"]["place"]["kind"] == local["kind"]
            and "Local" in local["kind"], "unexpected promoted reference")
    if "Use" in init:
        integer = init["Use"][0]["Const"]["Value"][1][0]["Integer"]
        width, value = integer.get("Unsigned") or integer["Signed"]
        return value + width.lower()
    adt, values = init["Aggregate"]
    type_ref, variant, _ = adt["Adt"]
    decl = types[type_ref["id"]]
    item, = [v for v in decl["kind"]["Enum"] if v["id"] == variant]
    require(not values and not item["fields"] and decl["item_meta"]["is_local"],
            "expected local fieldless enum key")
    return _path(decl).split("::")[-1] + "::" + item["name"]


def _place(place, locals_, globals_, functions, types):
    k = place["kind"]
    if "Global" in k:
        return _promoted(globals_[k["Global"]["id"]], functions, types)
    if "Projection" in k:
        base, projection = k["Projection"]
        require(projection == "Deref", "unsupported storage key projection")
        return _place(base, locals_, globals_, functions, types)
    return locals_.get(k["Local"])


def _observed(data, origin):
    functions = _index(data["fun_decls"])
    globals_ = _index(data["global_decls"])
    types = _index(data["type_decls"])
    fn = functions[origin["llbc_id"]]
    require(_path(fn) == origin["rust"] and fn["item_meta"]["is_local"], "changed LLBC method")
    locals_ = {}
    def place(node):
        return _place(node, locals_, globals_, functions, types)

    def operand(node):
        if "Copy" in node:
            return place(node["Copy"][0])
        if "Const" in node:
            return None
        return place(node.get("Move") or node["Read"])

    calls = []
    for tag, node in _straight(fn["body"]["Structured"]["body"]):
        if tag == "Assign":
            dest, rhs = node
            value = None
            if "Use" in rhs:
                value = operand(rhs["Use"][0])
            elif "Ref" in rhs:
                value = place(rhs["Ref"]["place"])
            else:
                require("Aggregate" in rhs or "BinaryOp" in rhs, "unsupported storage assignment")
            locals_[dest["kind"]["Local"]] = value
        else:
            call = node["call"]
            callee = functions[call["func"]["Regular"]["kind"]["Fun"]]
            require(not callee["item_meta"]["is_local"], "unexpected local helper")
            path = _path(callee)
            args = [operand(a) for a in call["args"]]
            key = literal = None
            if path in DURABILITY:
                require(args == [ENV], "durability receiver differs from SDK storage")
            if path in (STORE + "get", STORE + "set"):
                require(args[0] in DURABILITY, "unexpected storage receiver")
                key = args[1]
                require(key and "::" in key, "unresolved storage key")
                if path == STORE + "set":
                    literal = args[2]
            calls.append((path, len(args), key, literal))
            locals_[node["dest"]["kind"]["Local"]] = path if path == ENV or path in DURABILITY else None
    return calls


def _expected(method, fields):
    effects = effect_records.of(method)
    stores = {STORE + fields[e.field]["storage"] for e in effects if isinstance(e, effect_records.Storage)}
    require(len(stores) == 1 and stores <= DURABILITY, "expected one supported storage durability")
    calls = [(ENV, 1, None, None), (stores.pop(), 1, None, None)]
    for item in effects:
        op, value = item.op, effect_records.value_of(item) or ""
        checked = re.search(r"\.(checked_add|checked_sub)\(", value)
        if checked:
            calls.extend([("core::num::" + checked[1], 2, None, None), (UNWRAP, 1, None, None)])
        if isinstance(item, (Set, Get)):
            info = fields[item.field]
            match = re.fullmatch(r"([0-9][0-9_]*)([iu](?:32|64|128))?", value.strip("()"))
            literal = str(int(match[1].replace("_", ""))) + info["type"] if match else None
            calls.append((STORE + op, 2 if op == "get" else 3, info["key"], literal))
            if isinstance(item, Get):
                calls.append((UNWRAP + "_or", 2, None, None) if item.default is not None else (UNWRAP, 1, None, None))
        elif isinstance(item, MapSet):
            calls.append((MAP + "set", 3, None, None))
        elif isinstance(item, Let) and value.startswith("Map::new("):
            calls.append((MAP + "new", 1, None, None))
        elif isinstance(item, Let) and ".get(" in value:
            if ".clone()" in value:
                calls.append(("soroban_sdk::address::clone", 1, None, None))
            calls.extend([(MAP + "get", 2, None, None), (UNWRAP + "_or", 2, None, None)])
        else:
            require(isinstance(item, Let) and (checked or re.fullmatch(r"\w+(?:[+-]\w+)?", value.strip("()"))),
                    "unsupported source effect in LLBC review")
    for value in method.get("result_expressions", []):
        checked = re.search(r"\.(checked_add|checked_sub)\(", value)
        if checked:
            calls.extend([("core::num::" + checked[1], 2, None, None), (UNWRAP, 1, None, None)])
    return calls


def review(llbc, origin, method, fields):
    """Compare call order, arities, promoted keys and literal initializers."""
    try:
        actual = _observed(json.loads(llbc.read_bytes())["translated"], origin)
        expected = _expected(method, fields)
        require(actual == expected, f"{origin['rust']}: LLBC calls or keys differ, expected {expected}, found {actual}")
        return dict(format="srbl-storage-review-v1", status="matched", correspondence="open",
                    control_flow="straight-line", calls=[dict(path=p, arity=n, key=k, literal=v)
                                                        for p, n, k, v in actual])
    except (KeyError, IndexError, ValueError, TypeError, AttributeError) as error:
        raise CheckError(f"unrecognized storage LLBC or effect: {error}") from error
