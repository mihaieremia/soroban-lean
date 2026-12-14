"""Terminate calls to `!`-returning functions in Charon LLBC before Aeneas.

Charon emits a call whose destination has type `!` (for example the Soroban
SDK's `Env::panic_with_error`, which `panic_with_error!` expands to) without
a terminator after it. The pinned Aeneas then reaches the end of that path
with no return and no panic and rejects the whole function with
"evaluate_function_symbolic failed ... Unexpected result: Cps.Unit".

Rust's type system guarantees that such a call never returns. This pass adds
an explicit panic right after it and drops the statements that follow, which
are unreachable. Only failure is modeled: the error value and whether the
callee traps or loops are not. Every rewrite is reported, and callers record
it as an assumption. Nothing else in the file changes.
"""
import copy
import json
from pathlib import Path

from .execution import digest, require

ASSUMPTION = ("Calls to functions returning `!` (such as Env::panic_with_error) end the path in a "
              "panic. The error value and the callee body are not modeled.")


def _never_ids(data):
    ids = set()

    def walk(o):
        if isinstance(o, dict):
            value = o.get("Value")
            if isinstance(value, list) and len(value) == 2 and value[1] == "Never":
                ids.add(value[0])
            for v in o.values():
                walk(v)
        elif isinstance(o, list):
            for v in o:
                walk(v)
    walk(data)
    return ids


def _is_never(ty, never):
    return ty == "Never" or (isinstance(ty, dict) and (
        ty.get("Deduplicated") in never or (isinstance(ty.get("Value"), list) and ty["Value"][1] == "Never")))


def _max_id(o):
    best = -1
    if isinstance(o, dict):
        if "statements" in o and isinstance(o.get("id"), int):
            best = o["id"]
        if "kind" in o and isinstance(o.get("id"), int):
            best = max(best, o["id"])
        for v in o.values():
            best = max(best, _max_id(v))
    elif isinstance(o, list):
        for v in o:
            best = max(best, _max_id(v))
    return best


def _renumber(o, counter):
    if isinstance(o, dict):
        if isinstance(o.get("id"), int) and ("statements" in o or "kind" in o):
            o["id"] = next(counter)
        for v in o.values():
            _renumber(v, counter)
    elif isinstance(o, list):
        for v in o:
            _renumber(v, counter)


def _name(data, func):
    regular = func.get("Regular", {}) if isinstance(func, dict) else {}
    fun = regular.get("kind", {}).get("Fun") if isinstance(regular.get("kind"), dict) else None
    decls = data["translated"]["fun_decls"]
    if isinstance(fun, int) and 0 <= fun < len(decls) and decls[fun]:
        return decls[fun]["item_meta"]["name"], fun
    return None, None


def _path(name):
    """Join the Ident components, as extraction.source_inventory does."""
    return "::".join(part["Ident"][0] for part in name if "Ident" in part) if name else None


def rewrite(data):
    """Rewrite LLBC data in place; return one record per terminated call."""
    never = _never_ids(data)
    records = []
    for decl in data["translated"]["fun_decls"]:
        if not decl or not isinstance(decl.get("body"), dict) or "Structured" not in decl["body"]:
            continue
        body = decl["body"]["Structured"]
        counter = iter(range(_max_id(body) + 1, 1 << 62))
        owner = _path(decl["item_meta"]["name"])

        def block(b):
            statements = b["statements"]
            for i, st in enumerate(statements):
                kind = st.get("kind")
                if isinstance(kind, dict) and "Call" in kind:
                    call = kind["Call"]
                    following = statements[i + 1]["kind"] if i + 1 < len(statements) else None
                    terminated = isinstance(following, dict) and ("Panic" in following or "Abort" in following)
                    if _is_never(call["dest"].get("ty"), never) and not terminated:
                        name, fun = _name(data, call["call"]["func"])
                        require(name is not None, f"diverging call without a function name in {owner}")
                        unwind = copy.deepcopy(call["on_unwind"])
                        _renumber(unwind, counter)
                        panic = dict(span=st["span"], id=next(counter),
                                     kind={"Panic": {"name": name, "on_unwind": unwind}}, comments_before=[])
                        dropped = len(statements) - i - 1
                        del statements[i + 1:]
                        statements.append(panic)
                        records.append(dict(id=decl["def_id"], function=owner, callee=_path(name),
                                            dropped_statements=dropped))
                        return
                for nested in _blocks(kind):
                    block(nested)

        block(body["body"])
    return records


def _blocks(kind):
    """Yield the statement blocks nested in one statement kind (not unwind blocks)."""
    if not isinstance(kind, dict):
        return
    for key, value in kind.items():
        if key == "Call":
            continue
        yield from _find(value)


def _find(o):
    if isinstance(o, dict):
        if "statements" in o and isinstance(o["statements"], list):
            yield o
            return
        for k, v in o.items():
            if k != "on_unwind":
                yield from _find(v)
    elif isinstance(o, list):
        for v in o:
            yield from _find(v)


def terminate(llbc):
    """Rewrite one LLBC file, keeping Charon's original beside it. Return the evidence record."""
    llbc = Path(llbc)
    original = llbc.with_name("contract.charon.llbc")
    require(not original.exists(), f"LLBC already rewritten: {llbc}")
    text = llbc.read_text()
    data = json.loads(text)
    records = rewrite(data)
    if not records:
        return None
    llbc.rename(original)
    llbc.write_text(json.dumps(data))
    return dict(name="terminate_diverging_calls", charon_llbc_sha256=digest(original),
                rewritten_llbc_sha256=digest(llbc), calls=records, assumption=ASSUMPTION)
