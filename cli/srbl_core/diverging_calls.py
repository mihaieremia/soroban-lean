"""Terminate calls to `!`-returning functions in Charon LLBC before Aeneas.

Charon emits a call whose destination has type `!` (for example the Soroban
SDK's `Env::panic_with_error`, which `panic_with_error!` expands to) without
a terminator after it. The pinned Aeneas then reaches the end of that path
with no return and no panic and rejects the whole function with
"evaluate_function_symbolic failed ... Unexpected result: Cps.Unit".

Rust's type system guarantees that such a call never returns. This pass
keeps the call, appends an explicit panic on its normal-return edge and drops
the statements that follow in its block, which are unreachable. A callee that
loops forever is modeled as a panic too. Only calls whose callee is declared
to return `!` are rewritten; a generic callee instantiated at `!` is left
alone and reported, so Aeneas still rejects it.

`terminate` keeps Charon's original as contract.charon.llbc and writes
contract.rewrite.json beside them. Every consumer of a contract.llbc reads it
through `recorded`, which verifies both digests and returns the assumption to
state, so no evidence derived from a rewritten LLBC can omit it.
"""
import copy
import json
from pathlib import Path

from .execution import CheckError, digest, require

ASSUMPTION = ("Charon LLBC rewrite: each call to a function declared to return `!` (such as "
              "Env::panic_with_error) is kept, an explicit panic is appended on its return edge and the "
              "statements after it in the same block are dropped as unreachable. The callee's error value "
              "is not modeled, and a callee that never terminates is modeled as a panic.")
ORIGINAL = "contract.charon.llbc"
RECORD = "contract.rewrite.json"
_SUMMARY = ("name", "charon_llbc_sha256", "rewritten_llbc_sha256")


def _never_ids(data):
    """Return the interned id of the `!` type; Charon interns each type once.

    The first occurrence carries the definition and may sit in any type
    position (a local's ty, a signature output, a generic argument list), so
    search everywhere. Only a type interns the bare payload "Never".
    """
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
    walk(data["translated"])
    require(len(ids) <= 1, f"expected at most one interned Never type, found {sorted(ids)}")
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
        return decls[fun]["item_meta"]["name"], decls[fun]
    return None, None


def _path(name):
    """Join the Ident components, as extraction.source_inventory does."""
    return "::".join(part["Ident"][0] for part in name if "Ident" in part) if name else None


def rewrite(data):
    """Rewrite LLBC data in place; return one record per terminated call."""
    never = _never_ids(data)
    records, skipped = [], []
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
                        name, callee = _name(data, call["call"]["func"])
                        require(name is not None, f"diverging call without a function name in {owner}")
                        if not _is_never(callee["signature"]["output"], never):
                            # A generic return type instantiated at `!`: not
                            # a declared divergence, so leave it to Aeneas.
                            skipped.append(dict(id=decl["def_id"], function=owner, callee=_path(name)))
                            continue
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
    return records, skipped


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
    """Rewrite one LLBC file, keeping Charon's original and the record beside it."""
    llbc = Path(llbc)
    original, record = llbc.with_name(ORIGINAL), llbc.with_name(RECORD)
    require(not original.exists() and not record.exists(), f"LLBC already rewritten: {llbc}")
    data = json.loads(llbc.read_text())
    records, skipped = rewrite(data)
    if not records:
        return None
    llbc.rename(original)
    llbc.write_text(json.dumps(data))
    result = dict(name="terminate_diverging_calls", charon_llbc_sha256=digest(original),
                  rewritten_llbc_sha256=digest(llbc), calls=records, assumption=ASSUMPTION)
    if skipped:
        result["generic_never_calls"] = skipped
    record.write_text(json.dumps(result, indent=1, sort_keys=True))
    return result


def recorded(llbc):
    """Return the verified rewrite record for a contract.llbc, or None if Charon's output is unchanged.

    Fails if only part of a rewrite is present or if either LLBC differs from
    its recorded digest, so a rewritten LLBC can never pass as Charon's.
    """
    llbc = Path(llbc)
    original, record = llbc.with_name(ORIGINAL), llbc.with_name(RECORD)
    if not original.exists() and not record.exists():
        return None
    require(original.is_file() and record.is_file() and llbc.is_file(),
            f"incomplete diverging-call rewrite beside {llbc}")
    try:
        result = json.loads(record.read_text())
    except ValueError as error:
        raise CheckError(f"unreadable rewrite record {record}: {error}") from error
    require(isinstance(result, dict) and result.get("name") == "terminate_diverging_calls"
            and result.get("assumption") == ASSUMPTION, f"unexpected rewrite record {record}")
    require(digest(original) == result["charon_llbc_sha256"] and digest(llbc) == result["rewritten_llbc_sha256"],
            f"LLBC differs from its diverging-call rewrite record: {llbc}")
    return result


def pins(llbc):
    """Return {path: sha256} for the rewrite's companion files, empty when there was no rewrite."""
    llbc = Path(llbc)
    result = recorded(llbc)
    if result is None:
        return {}
    return {llbc.with_name(ORIGINAL): result["charon_llbc_sha256"], llbc.with_name(RECORD): digest(llbc.with_name(RECORD))}


def summarize(result):
    """The rewrite fields carried in evidence: digests and every rewritten call."""
    summary = {k: result[k] for k in _SUMMARY}
    summary["calls"] = [{k: c[k] for k in ("function", "callee", "dropped_statements")} for c in result["calls"]]
    if result.get("generic_never_calls"):
        summary["generic_never_calls"] = result["generic_never_calls"]
    return summary


def evidence(llbc):
    """Fields to merge into any evidence, binding or verdict derived from this LLBC."""
    result = recorded(llbc)
    if result is None:
        return {}
    return dict(assumptions=[ASSUMPTION], llbc_rewrite=summarize(result))


def merge(target, llbc):
    """Merge `evidence(llbc)` into a dict in place, appending to its assumptions list."""
    extra = evidence(llbc)
    if extra:
        assumptions = target.setdefault("assumptions", [])
        if ASSUMPTION not in assumptions:
            assumptions.append(ASSUMPTION)
        target["llbc_rewrite"] = extra["llbc_rewrite"]
    return target


def bind(bindings, llbc):
    """Pin Charon's original and the rewrite record in a proof binding, after verifying them."""
    result = recorded(llbc)
    if result is not None:
        bindings["charon_llbc_sha256"] = result["charon_llbc_sha256"]
        bindings["llbc_rewrite_sha256"] = digest(Path(llbc).with_name(RECORD))
    return bindings


def attach(item, llbc):
    """State the rewrite on a reviewed proof item and pin it in the item's bindings."""
    merge(item, llbc)
    if "bindings" in item:
        bind(item["bindings"], llbc)
    return item
