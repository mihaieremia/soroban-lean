"""LLBC control-flow graph, path enumeration, Result/? rollback, and loop summaries.

Implements Phase C of the LLBC effect IR (SPEC: srbl-llbc-effects-v1):
- Explicit CFG construction over Charon LLBC `Structured` blocks.
- Branch condition extraction and arm pruning for `Switch` (`Discriminant`, `Value`)
  and `Option`/`Result` `match` expressions.
- `Result`/`Option` `?` propagation (`core::result::branch`, `core::option::branch`,
  `core::ops::try_trait::Try::branch`, `from_residual`) with `outcome="err"` rollback
  edges that never leak `Ok`-path effects.
- `Assert`, `Panic`, `Abort`, and `unwrap`/`expect` (`core::option`, `core::result`,
  `soroban_sdk::unwrap::*_optimized`) as explicit failure edges (`outcome="panic"`).
- Fail-closed loop summaries: storage-write-free loops (pure math, read-only, or
  event-only) are summarized and modified locals are havoced; loops that write storage
  or hit opaque may-write callees fail closed with `may_write=True`.
"""
import json

from .evidence import fingerprint

FORMAT = "srbl-llbc-effects-v2"
MAX_PATHS = 256
MAX_STATES = 8192
MAX_LOOP_STATES = 4096
MAX_DEPTH = 16

_UNWRAPS = {
    "unwrap": "unwrap",
    "expect": "expect",
    "unwrap_optimized": "unwrap",
    "expect_optimized": "expect",
    "unwrap_or": "unwrap_or",
    "unwrap_or_default": "unwrap_or",
    "unwrap_or_else": "unwrap_or_else",
}
_TRY_BRANCH_SUFFIXES = ("::branch",)
_TRY_BRANCH_PREFIXES = ("core::result::", "core::option::", "core::ops::try_trait::")
_FROM_RESIDUAL_SUFFIXES = ("::from_residual",)


class Unsupported(Exception):
    """Raised when an unsupported LLBC construct forces fail-closed handling."""


def _opaque(reason):
    return {"opaque": reason}


def _walk(value):
    stack = [value]
    while stack:
        item = stack.pop()
        if isinstance(item, dict):
            yield item
            stack.extend(item.values())
        elif isinstance(item, list):
            stack.extend(item)


# ---------------------------------------------------------------------------
# Explicit CFG builder over Charon LLBC Structured blocks.


def build_cfg(block, program=None):
    """Build an explicit CFG dict {entry, nodes, edges} for a Structured block.

    Each node has {id, kind, stmts}; each edge has {src, dst, label}.
    """
    nodes = []
    edges = []

    def new_node(kind, stmts=None):
        nid = len(nodes)
        nodes.append({"id": nid, "kind": kind, "stmts": list(stmts or [])})
        return nid

    def emit_block(blk, entry_id):
        cur = entry_id
        for stmt in blk.get("statements", []):
            kind = stmt["kind"]
            tag = next(iter(kind)) if isinstance(kind, dict) else kind
            if tag in ("StorageLive", "StorageDead", "Borrowck", "Nop", "PlaceMention", "Drop"):
                continue
            if tag == "Switch":
                sw = kind["Switch"]
                data = sw["data"]
                branches = sw["branches"]
                join = new_node("join")
                scrutinee = "discriminant" if "Discriminant" in data["scrutinee"] else "value"
                nodes[cur]["kind"] = f"switch:{scrutinee}"
                for val, idx in data["branches"]:
                    arm_entry = new_node("block")
                    edges.append({"src": cur, "dst": arm_entry, "label": {"case": _short_case(val)}})
                    arm_exit = emit_block(branches[idx], arm_entry)
                    if arm_exit is not None:
                        edges.append({"src": arm_exit, "dst": join, "label": {"seq": True}})
                if data.get("fallback") is not None:
                    fb_entry = new_node("block")
                    edges.append({"src": cur, "dst": fb_entry, "label": {"fallback": True}})
                    fb_exit = emit_block(branches[data["fallback"]], fb_entry)
                    if fb_exit is not None:
                        edges.append({"src": fb_exit, "dst": join, "label": {"seq": True}})
                cur = join
                continue
            if tag == "Loop":
                loop_head = new_node("loop_head")
                loop_exit = new_node("loop_exit")
                edges.append({"src": cur, "dst": loop_head, "label": {"enter_loop": True}})
                body_exit = emit_block(kind["Loop"], loop_head)
                if body_exit is not None:
                    edges.append({"src": body_exit, "dst": loop_head, "label": {"loop_back": True}})
                edges.append({"src": loop_head, "dst": loop_exit, "label": {"loop_break": True}})
                cur = loop_exit
                continue
            if tag == "Assert":
                nodes[cur]["stmts"].append("Assert")
                fail_node = new_node("panic")
                ok_node = new_node("block")
                expected = kind["Assert"]["assert"].get("expected", True)
                edges.append({"src": cur, "dst": ok_node, "label": {"assert": expected}})
                edges.append({"src": cur, "dst": fail_node, "label": {"assert": not expected}})
                cur = ok_node
                continue
            if tag in ("Return", "Panic", "Abort", "UndefinedBehavior", "Diverge", "Break", "Continue"):
                term_node = new_node(tag.lower())
                edges.append({"src": cur, "dst": term_node, "label": {"terminator": tag.lower()}})
                return None
            if tag == "Call" and program is not None:
                c = kind["Call"].get("call", kind["Call"])
                fid = program.callee(c["func"])
                label = program.paths.get(fid, f"#{fid}") if fid is not None else "unresolved"
                nodes[cur]["stmts"].append(f"Call:{label}")
            else:
                nodes[cur]["stmts"].append(tag)
        return cur

    entry = new_node("entry")
    exit_node = emit_block(block, entry)
    if exit_node is not None:
        ret = new_node("return")
        edges.append({"src": exit_node, "dst": ret, "label": {"terminator": "return"}})
    return {"entry": entry, "nodes": nodes, "edges": edges}


def _short_case(val):
    if isinstance(val, dict) and "Deduplicated" in val:
        return f"const#{val['Deduplicated']}"
    return json.dumps(val)[:40]


# ---------------------------------------------------------------------------
# Program wrapper (compatible with llbc_effects._Program).


def Program(data):
    """Build a Program table via `llbc_effects._Program`."""
    from . import llbc_effects
    return llbc_effects._Program(data)


def _get(term, field):
    """Project a field from a term: from a constructor, an update, closure, or symbolically."""
    while isinstance(term, dict) and "with" in term:
        if term["field"] == field:
            return term["value"]
        term = term["with"]
    if isinstance(term, dict) and "ctor" in term:
        fields = term.get("fields") or {}
        if field in fields:
            return fields[field]
    if isinstance(term, dict) and "closure" in term:
        caps = term.get("captures") or []
        if str(field).isdigit() and int(field) < len(caps):
            return caps[int(field)]
    if isinstance(term, dict) and "ref" in term:
        return None
    return {"field": field, "of": term}


def _set(term, path, value):
    if not path:
        return value
    head, rest = path[0], path[1:]
    inner = _set(_get(term, head), rest, value) if rest else value
    if isinstance(term, dict) and "ctor" in term and head in (term.get("fields") or {}):
        fields = dict(term["fields"])
        fields[head] = inner
        return dict(term, fields=fields)
    return {"with": term, "field": head, "value": inner}


def _known_variant(term):
    if isinstance(term, dict) and "ctor" in term:
        return term.get("variant")
    if isinstance(term, dict) and "external_ok" in term:
        return None
    return None


def _known_value(term):
    if isinstance(term, dict) and "const" in term and isinstance(term["const"], (int, bool)):
        return int(term["const"]) if isinstance(term["const"], bool) else term["const"]
    return None


def _deref_ref_val(term, state, seen=None):
    """Dereference nested `{'ref': [cell, path]}` chains inside `term`."""
    if seen is None:
        seen = set()
    while isinstance(term, dict) and "ref" in term:
        cell, path = term["ref"]
        key = (cell, tuple(path) if isinstance(path, (list, tuple)) else path)
        if key in seen:
            return _opaque("cyclic ref")
        seen.add(key)
        inner = state.memory.get(cell)
        for field in path:
            inner = _deref_ref_val(inner, state, seen)
            inner = _get(inner, field)
        term = inner
    return term


def _close(term, state, depth=0, _budget=None):
    if not isinstance(term, (dict, list)):
        return term
    if _budget is None:
        _budget = [4096]
    _budget[0] -= 1
    if depth > 24 or _budget[0] <= 0:
        return [_opaque("deep term")] if isinstance(term, list) else _opaque("deep term")
    if isinstance(term, dict):
        if "ref" in term:
            return _close(_deref_ref_val(term, state), state, depth + 1, _budget)
        return {k: _close(v, state, depth + 1, _budget) for k, v in term.items()}
    if isinstance(term, list):
        return [_close(v, state, depth + 1, _budget) for v in term]
    return term


# ---------------------------------------------------------------------------
# Control-flow hooks: Result/?, Option/unwrap, Switch, Loops.


def is_try_branch(path):
    return any(path.startswith(p) for p in _TRY_BRANCH_PREFIXES) and any(
        path.endswith(s) for s in _TRY_BRANCH_SUFFIXES
    )


def is_from_residual(path):
    return any(path.endswith(s) for s in _FROM_RESIDUAL_SUFFIXES)


def is_unwrap_call(path):
    if not (path.startswith("core::option::") or path.startswith("core::result::")
            or path.startswith("soroban_sdk::unwrap::")):
        return None
    name = path.rsplit("::", 1)[-1]
    return _UNWRAPS.get(name)


def handle_try_call(path, args):
    """Handle Try::branch / core::result::branch / core::option::branch."""
    if not is_try_branch(path):
        return None
    inner = args[0] if args else _opaque("try_arg")
    kind = "option" if path.startswith("core::option::") else "result"
    return {"try_branch": inner, "kind": kind}


def handle_from_residual(path, args):
    """Handle FromResidual::from_residual for ? error propagation."""
    if not is_from_residual(path):
        return None
    residual = args[0] if args else _opaque("residual")
    kind = "option" if "option" in path else "result"
    return {"residual": residual, "kind": kind}


def is_err_return(term):
    """True when a return value represents an Err/None/? residual rollback."""
    if not isinstance(term, dict):
        return False
    if "residual" in term:
        return True
    if "ctor" in term and term.get("variant") in ("Err", "None"):
        return True
    return False


def classify_outcome(state):
    """Classify a finished state's path outcome: 'ok', 'err', or 'panic'."""
    if state.outcome == "panic":
        return "panic"
    if is_err_return(_close(state.ret, state)):
        return "err"
    return "ok"


def _unwrap_fork(kind, arg, state):
    """Split unwrap/expect into (ok_state, panic_state) unless statically known."""
    variant = _known_variant(arg)
    if variant in ("Some", "Ok"):
        fields = arg.get("fields") or {}
        return [("ok", state, fields.get("0", {"unwrap": arg, "kind": kind}))]
    if variant in ("None", "Err"):
        fail = state.fork()
        fail.outcome = "panic"
        return [("panic", fail, None)]
    if kind in ("unwrap_or", "unwrap_or_else"):
        return [("ok", state, {"unwrap": arg, "kind": kind})]
    # Symbolic Option/Result: fork ok vs panic edge.
    ok = state
    fail = state.fork()
    ok.conditions.append({"term": {"discriminant": arg}, "not_in": ["None", "Err"]})
    fail.conditions.append({"term": {"discriminant": arg}, "in": ["None", "Err"]})
    fail.outcome = "panic"
    return [("ok", ok, {"unwrap": arg, "kind": kind}), ("panic", fail, None)]


def _try_switch_arms(scrutinee_term, case_values, state):
    """Resolve ControlFlow::Continue vs Break for a Try::branch scrutinee.

    Handles both single-layer Option/Result and nested Result<Result<T, E1>, E2>
    returned by `Env::try_invoke_contract`.
    """
    inner = scrutinee_term["try_branch"]
    kind = scrutinee_term.get("kind", "result")
    ok_var = "Some" if kind == "option" else "Ok"
    err_var = "None" if kind == "option" else "Err"
    known = _known_variant(inner)
    is_nested_invoke = isinstance(inner, dict) and (
        ("external_result" in inner and inner.get("fallible"))
        or "external_ok" in inner
    )
    results = []
    for case, idx in case_values:
        is_continue = case in ("Continue", 0)
        is_break = case in ("Break", 1)
        if known is not None:
            if (is_continue and known != ok_var) or (is_break and known != err_var):
                continue
        branch = state.fork() if len(case_values) > 1 else state
        if is_continue:
            if known is None:
                branch.conditions.append({"term": {"discriminant": inner}, "equals": ok_var})
            if known == ok_var:
                val = (inner.get("fields") or {}).get("0")
            elif isinstance(inner, dict) and "external_result" in inner and inner.get("fallible"):
                # Outer Ok of try_invoke_contract yields inner Result<T, ConversionError>.
                val = {"external_ok": inner["external_result"], "unwrap": inner, "kind": "try_invoke_outer"}
            elif isinstance(inner, dict) and "external_ok" in inner:
                # Inner Ok of try_invoke_contract yields decoded T.
                val = {"unwrap": inner, "kind": "try_invoke_inner", "external_id": inner["external_ok"]}
            else:
                val = {"unwrap": inner, "kind": "try"}
            cf_term = {"ctor": "ControlFlow", "variant": "Continue", "fields": {"0": val}}
        elif is_break:
            if known is None:
                branch.conditions.append({"term": {"discriminant": inner}, "equals": err_var})
            if is_nested_invoke:
                err_payload = {"external_err": inner.get("external_result", inner.get("external_ok")), "source": inner}
                cf_term = {"ctor": "ControlFlow", "variant": "Break", "fields": {"0": err_payload}}
            else:
                cf_term = {"ctor": "ControlFlow", "variant": "Break", "fields": {"0": inner}}
        else:
            cf_term = None
        results.append((idx, branch, cf_term))
    return results


def assert_states(assertion, extractor, frame, state):
    """Evaluate Assert, folding constant conditions and forking symbolic ones."""
    cond = extractor._deref(extractor._operand(assertion["cond"], frame, state), state)
    expected = bool(assertion["expected"])
    known = _known_value(cond)
    if known is not None:
        if bool(known) == expected:
            return [state]
        fail = state.fork()
        fail.outcome = "panic"
        return [fail]
    ok = state
    fail = state.fork()
    ok.conditions.append({"term": cond, "equals": expected})
    fail.conditions.append({"term": cond, "equals": not expected})
    fail.outcome = "panic"
    return [ok, fail]


def _has_iterator_exit(loop_block):
    """True if loop_block has a conditional Break 0 (e.g. for_each / while-let loop)."""
    for stmt in loop_block.get("statements", []):
        kind = stmt.get("kind")
        if isinstance(kind, dict) and "Switch" in kind:
            for br in kind["Switch"].get("branches", []):
                for inner in br.get("statements", []):
                    ik = inner.get("kind")
                    if isinstance(ik, dict) and ik.get("Break") == 0:
                        return True
    return False


def summarize_loop(loop_block, frame, state, extractor, depth, stack, loop_id=None):
    """Analyze one loop body and summarize (pure or for_each) or fail closed."""
    if loop_id is None:
        n = getattr(extractor, "_loop_counter", 0) + 1
        extractor._loop_counter = n
        loop_id = f"loop_{n}"
    probe = state.fork()
    probe.effects = []
    probe.effect_pcs = []
    probe.conditions = []
    probe.condition_pcs = []
    probe.asserts = []
    probe.math_ops = []
    probe.modified_cells = set()
    saved_panics = getattr(extractor, "_panics", 0)
    extractor._panics = 0
    acc_eff_list = getattr(extractor, "_acc_eff", None)
    acc_eff_start = len(acc_eff_list) if isinstance(acc_eff_list, list) else 0
    acc_epc_start = len(getattr(extractor, "_acc_epc", []))
    acc_a_start = len(getattr(extractor, "_acc_asserts", []))
    acc_m_start = len(getattr(extractor, "_acc_math", []))
    acc_c_start = len(getattr(extractor, "_acc_conds", []))
    try:
        body_states = extractor._block(loop_block, frame, [probe], depth, stack)
        loop_panics = extractor._panics
    except Exception as exc:
        extractor._panics = saved_panics
        if type(exc).__name__ != "Unsupported":
            raise
        state.effects.append({
            "effect": "opaque",
            "reason": f"loop_unsummarizable: {exc}",
            "may_write": True,
            "loop_id": loop_id,
            "loop_summary": None,
        })
        return [state]
    extractor._panics = saved_panics + loop_panics
    if len(body_states) > MAX_LOOP_STATES:
        state.effects.append({
            "effect": "opaque",
            "reason": "loop_too_many_paths",
            "may_write": True,
            "loop_id": loop_id,
            "loop_summary": None,
        })
        return [state]
    harvested_effects = (
        list(extractor._acc_eff[acc_eff_start:]) if isinstance(acc_eff_list, list) else []
    )
    all_effects = harvested_effects + [e for s in body_states for e in s.effects]
    all_epcs = (list(extractor._acc_epc[acc_epc_start:]) if hasattr(extractor, "_acc_epc") else []) + [
        epc for s in body_states for epc in s.effect_pcs
    ]
    all_asserts = (list(extractor._acc_asserts[acc_a_start:]) if hasattr(extractor, "_acc_asserts") else []) + [
        a for s in body_states for a in s.asserts
    ]
    all_math = (list(extractor._acc_math[acc_m_start:]) if hasattr(extractor, "_acc_math") else []) + [
        m for s in body_states for m in s.math_ops
    ]
    all_conds = (list(extractor._acc_conds[acc_c_start:]) if hasattr(extractor, "_acc_conds") else []) + [
        c for s in body_states for c in s.condition_pcs
    ]
    writes = [e for e in all_effects if _effect_may_write(e)]
    opaques_mw = [e for e in all_effects if e.get("effect") == "opaque" and e.get("may_write", True)]
    outer_jumps = [s for s in body_states if s.outcome in ("break", "continue") and s.jump_depth > 0]
    has_exit = any(s.outcome == "break" and s.jump_depth == 0 for s in body_states)
    if opaques_mw or outer_jumps:
        reason = "loop_outer_jump" if outer_jumps else "loop_writes_storage"
        state.effects.append({
            "effect": "opaque",
            "reason": reason,
            "may_write": True,
            "loop_id": loop_id,
            "loop_summary": None,
        })
        return [state]
    if writes:
        if not (has_exit and _has_iterator_exit(loop_block)):
            state.effects.append({
                "effect": "opaque",
                "reason": "loop_writes_storage",
                "may_write": True,
                "loop_id": loop_id,
                "loop_summary": None,
            })
            return [state]
        per_item_paths = []
        written_keys = []
        seen_w = set()
        seen_p = set()
        for s in body_states:
            if s.outcome == "break" and s.jump_depth == 0 and not s.effects:
                continue
            closed_effs = [_close(e, s) for e in s.effects]
            for ce in closed_effs:
                if ce.get("effect") == "write":
                    wf = (ce.get("durability"), json.dumps(ce.get("key"), sort_keys=True))
                    if wf not in seen_w:
                        seen_w.add(wf)
                        written_keys.append({"durability": ce.get("durability"), "key": ce.get("key")})
            outcome = classify_outcome(s)
            pf = (outcome, fingerprint(closed_effs))
            if pf in seen_p:
                continue
            seen_p.add(pf)
            per_item_paths.append({
                "conditions": [_close(c, s) for c in s.conditions],
                "effects": closed_effs,
                "outcome": outcome,
            })
        modified = set()
        for s in body_states:
            modified.update(s.modified_cells)
        for cell in modified:
            if cell in state.memory:
                state.memory[cell] = {"opaque": "loop_value", "loop_id": loop_id}
                state.modified_cells.add(cell)
        state.effect_pcs.extend(all_epcs)
        state.asserts.extend(all_asserts)
        state.math_ops.extend(all_math)
        state.condition_pcs.extend(all_conds)
        state.effects.append({
            "effect": "loop",
            "loop_id": loop_id,
            "summary": {
                "kind": "for_each",
                "may_write": True,
                "written_keys": written_keys,
                "per_item_paths": per_item_paths,
                "panicking_arms": loop_panics,
            },
        })
        return [state]
    seen_keys = set()
    for eff in all_effects:
        fp = fingerprint(eff)
        if fp in seen_keys:
            continue
        seen_keys.add(fp)
        if eff.get("effect") == "read":
            state.effects.append(dict(eff, id=len(state.effects)))
        else:
            state.effects.append(eff)
    for target_list, src_list in (
        (state.effect_pcs, all_epcs),
        (state.asserts, all_asserts),
        (state.math_ops, all_math),
        (state.condition_pcs, all_conds),
    ):
        seen_t = {fingerprint(x) for x in target_list}
        for item in src_list:
            fp = fingerprint(item)
            if fp not in seen_t:
                seen_t.add(fp)
                target_list.append(item)
    has_exit = any(s.outcome == "break" and s.jump_depth == 0 for s in body_states)
    has_return = any(s.outcome == "return" for s in body_states)
    modified = set()
    for s in body_states:
        modified.update(s.modified_cells)
    out = []
    if has_return:
        for s in body_states:
            if s.outcome == "return":
                ret_state = state.fork()
                for cell in modified:
                    if cell in ret_state.memory:
                        ret_state.memory[cell] = {"opaque": "loop_value", "loop_id": loop_id}
                        ret_state.modified_cells.add(cell)
                ret_state.outcome = "return"
                ret_state.ret = s.ret
                out.append(ret_state)
    if has_exit or not has_return:
        exit_state = state.fork() if has_return else state
        for cell in modified:
            if cell in exit_state.memory:
                exit_state.memory[cell] = {"opaque": "loop_value", "loop_id": loop_id}
                exit_state.modified_cells.add(cell)
        out.insert(0, exit_state)
    return out or [state]


def _effect_may_write(eff):
    kind = eff.get("effect")
    if kind in ("write", "token", "external_call", "auth"):
        return True
    if kind == "opaque" and eff.get("may_write", True):
        return True
    return False


def enumerate_paths(program, fid):
    """Enumerate control-flow paths for one LLBC endpoint function."""
    from . import llbc_effects
    return llbc_effects.endpoint(program, fid)
