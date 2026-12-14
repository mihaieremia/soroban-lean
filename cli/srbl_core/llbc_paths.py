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
import copy
import json

from . import extraction
from .evidence import fingerprint

FORMAT = "srbl-llbc-effects-v1"
MAX_PATHS = 16
MAX_STATES = 256
MAX_LOOP_STATES = 64
MAX_DEPTH = 16

_STORAGE = "soroban_sdk::storage::"
_DURABILITY = {
    _STORAGE + "{soroban_sdk::storage::Persistent}": "persistent",
    _STORAGE + "{soroban_sdk::storage::Temporary}": "temporary",
    _STORAGE + "{soroban_sdk::storage::Instance}": "instance",
}
_HANDLES = {
    _STORAGE + "{soroban_sdk::storage::Storage}::" + d: d
    for d in ("persistent", "temporary", "instance")
}
_ENV = "soroban_sdk::env::{soroban_sdk::env::Env}::"
_ENV_STORAGE = _ENV + "storage"
_ENV_EVENTS = _ENV + "events"
_TOKEN_CLIENTS = (
    "soroban_sdk::token::{soroban_sdk::token::TokenClient}",
    "soroban_sdk::token::{soroban_sdk::token::StellarAssetClient}",
)
_TOKEN_METHODS = ("transfer", "transfer_from", "approve", "balance", "burn", "burn_from", "mint")
_ADDRESS = "soroban_sdk::address::{soroban_sdk::address::Address}::"
_EVENTS = "soroban_sdk::events::{soroban_sdk::events::Events}::publish"
_IDENTITY = ("::clone", "::into_val", "::from_val", "::into", "::from", "::to_owned", "::borrow", "::deref")
_UNWRAPS = {
    "unwrap": "unwrap",
    "expect": "expect",
    "unwrap_optimized": "unwrap",
    "expect_optimized": "expect",
    "unwrap_or": "unwrap_or",
    "unwrap_or_default": "unwrap_or",
    "unwrap_or_else": "unwrap_or_else",
}
_PANICS = (
    "core::panicking::",
    "soroban_sdk::env::{soroban_sdk::env::Env}::panic_with_error",
    "std::panicking::",
    "core::panic",
)
_EFFECTFUL = (
    "soroban_sdk::storage::",
    "soroban_sdk::events::",
    "soroban_sdk::token::",
    "soroban_sdk::deploy::",
    "soroban_sdk::prng::",
    _ENV + "invoke_contract",
    _ENV + "try_invoke_contract",
    _ADDRESS + "require_auth",
    "soroban_sdk::env::internal::",
    "soroban_env_host::",
    "soroban_env_common::env::",
)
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
            if tag in ("Return", "Panic", "Abort", "UndefinedBehavior", "Break", "Continue"):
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


class Program:
    """Pinned LLBC declarations, names, and constant tables."""

    def __init__(self, data):
        self.data = data
        self.table, _ = extraction._hash_consed(data)
        self.consts = {}
        pending = [data]
        while pending:
            node = pending.pop()
            if isinstance(node, dict):
                value = node.get("Const")
                if isinstance(value, dict) and "Value" in value and isinstance(value["Value"], list):
                    self.consts.setdefault(value["Value"][0], value["Value"][1])
                pending.extend(node.values())
            elif isinstance(node, list):
                pending.extend(node)
        self.types = {t["def_id"]: t for t in filter(None, data.get("type_decls", []))}
        self.type_names = {
            i: "::".join(p["Ident"][0] for p in t["item_meta"]["name"] if "Ident" in p)
            for i, t in self.types.items()
        }
        self.funs = {f["def_id"]: f for f in filter(None, data.get("fun_decls", []))}
        self.globals = {g["def_id"]: g for g in filter(None, data.get("global_decls", []))}
        self.impls = {t["def_id"]: t for t in filter(None, data.get("trait_impls", []))}
        trait_selves = {
            i: (impl["impl_trait"]["generics"]["types"] or [None])[0]
            for i, impl in self.impls.items()
        }
        self.paths = {
            i: extraction.item_path(f["item_meta"]["name"], self.type_names, self.table, trait_selves)
            for i, f in self.funs.items()
        }
        self.refs = {}
        for node in _walk(data):
            value = node.get("Value")
            if (isinstance(value, list) and len(value) == 2 and isinstance(value[1], dict)
                    and "trait_decl_ref" in value[1] and "kind" in value[1]):
                self.refs.setdefault(value[0], value[1])

    def body(self, fid):
        fun = self.funs.get(fid)
        if fun and isinstance(fun.get("body"), dict) and "Structured" in fun["body"]:
            return fun["body"]["Structured"]
        return None

    def local(self, fid):
        return bool(self.funs.get(fid, {}).get("item_meta", {}).get("is_local"))

    def callee(self, func):
        regular = func.get("Regular") if isinstance(func, dict) else None
        kind = (regular or {}).get("kind")
        if isinstance(kind, dict) and isinstance(kind.get("Fun"), int):
            return kind["Fun"]
        if isinstance(kind, dict) and "Trait" in kind:
            ref, index = kind["Trait"][0], kind["Trait"][1]
            if "Deduplicated" in ref:
                ref = self.refs.get(ref["Deduplicated"], {})
            elif "Value" in ref:
                ref = ref["Value"][1]
            impl_kind = ref.get("kind")
            if isinstance(impl_kind, dict) and "TraitImpl" in impl_kind:
                impl = self.impls.get(impl_kind["TraitImpl"]["id"])
                if impl and isinstance(index, int) and index < len(impl["methods"]) and impl["methods"][index]:
                    return impl["methods"][index]["skip_binder"]["id"]
        return None

    def ty(self, node):
        return extraction._ty(node, self.table)

    def adt(self, ty):
        ty = self.ty(ty)
        adt = ty.get("Adt") if isinstance(ty, dict) else None
        if isinstance(adt, dict) and isinstance(adt.get("id"), int):
            return adt["id"]
        return None

    def variant(self, adt, index):
        decl = self.types.get(adt)
        kind = decl.get("kind") if decl else None
        if isinstance(kind, dict) and "Enum" in kind:
            variants = kind["Enum"]
            if 0 <= index < len(variants):
                v = variants[index]
                return v["name"], [f.get("name") or str(k) for k, f in enumerate(v.get("fields", []))]
        if isinstance(kind, dict) and "Struct" in kind:
            return None, [f.get("name") or str(k) for k, f in enumerate(kind["Struct"])]
        return None, []


# ---------------------------------------------------------------------------
# Symbolic state & term helpers.


class State:
    """Symbolic execution state along one CFG path."""

    def __init__(self):
        self.memory = {}
        self.cells = 0
        self.effects = []
        self.conditions = []
        self.issues = []
        self.outcome = None  # None | "return" | "panic" | "break" | "continue"
        self.jump_depth = 0
        self.ret = None
        self.modified_cells = set()

    def fork(self):
        other = copy.copy(self)
        other.memory = dict(self.memory)
        other.effects = list(self.effects)
        other.conditions = list(self.conditions)
        other.issues = list(self.issues)
        other.modified_cells = set(self.modified_cells)
        return other

    def alloc(self, term=None):
        self.cells += 1
        self.memory[self.cells] = term
        return self.cells


class Frame:
    def __init__(self, fid, locals_):
        self.fid = fid
        self.locals = locals_


def _get(term, field):
    while isinstance(term, dict) and "with" in term:
        if term["field"] == field:
            return term["value"]
        term = term["with"]
    if isinstance(term, dict) and "ctor" in term:
        fields = term.get("fields") or {}
        if field in fields:
            return fields[field]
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
    return None


def _known_value(term):
    if isinstance(term, dict) and "const" in term and isinstance(term["const"], (int, bool)):
        return int(term["const"]) if isinstance(term["const"], bool) else term["const"]
    return None


def _close(term, state, depth=0):
    if depth > 64:
        return _opaque("deep term")
    if isinstance(term, dict):
        if "ref" in term:
            cell, path = term["ref"]
            inner = state.memory.get(cell)
            for field in path:
                inner = _get(inner, field)
            return _close(inner, state, depth + 1)
        return {k: _close(v, state, depth + 1) for k, v in term.items()}
    if isinstance(term, list):
        return [_close(v, state, depth + 1) for v in term]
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
    """Resolve ControlFlow::Continue vs Break for a Try::branch scrutinee."""
    inner = scrutinee_term["try_branch"]
    kind = scrutinee_term.get("kind", "result")
    ok_var = "Some" if kind == "option" else "Ok"
    err_var = "None" if kind == "option" else "Err"
    known = _known_variant(inner)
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
            val = (inner.get("fields") or {}).get("0") if known == ok_var else {"unwrap": inner, "kind": "try"}
            cf_term = {"ctor": "ControlFlow", "variant": "Continue", "fields": {"0": val}}
        elif is_break:
            if known is None:
                branch.conditions.append({"term": {"discriminant": inner}, "equals": err_var})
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


def summarize_loop(loop_block, frame, state, extractor, depth, stack, loop_id=None):
    """Analyze one loop body and either summarize (if storage-write-free) or fail closed."""
    if loop_id is None:
        n = getattr(extractor, "_loop_counter", 0) + 1
        extractor._loop_counter = n
        loop_id = f"loop_{n}"
    probe = state.fork()
    probe.effects = []
    probe.conditions = []
    probe.modified_cells = set()
    try:
        body_states = extractor._block(loop_block, frame, [probe], depth, stack)
    except Exception as exc:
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
    if len(body_states) > MAX_LOOP_STATES:
        state.effects.append({
            "effect": "opaque",
            "reason": "loop_too_many_paths",
            "may_write": True,
            "loop_id": loop_id,
            "loop_summary": None,
        })
        return [state]
    all_effects = [e for s in body_states for e in s.effects]
    writes = [e for e in all_effects if _effect_may_write(e)]
    outer_jumps = [s for s in body_states if s.outcome in ("break", "continue") and s.jump_depth > 0]
    if writes or outer_jumps:
        reason = "loop_writes_storage" if writes else "loop_outer_jump"
        state.effects.append({
            "effect": "opaque",
            "reason": reason,
            "may_write": True,
            "loop_id": loop_id,
            "loop_summary": None,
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
    modified = set()
    for s in body_states:
        modified.update(s.modified_cells)
    for cell in modified:
        if cell in state.memory:
            state.memory[cell] = {"opaque": "loop_value", "loop_id": loop_id}
            state.modified_cells.add(cell)
    has_exit = any(s.outcome == "break" and s.jump_depth == 0 for s in body_states)
    has_return = any(s.outcome == "return" for s in body_states)
    out = []
    if has_exit or not has_return:
        out.append(state)
    for s in body_states:
        if s.outcome == "return":
            ret_state = state.fork()
            ret_state.outcome = "return"
            ret_state.ret = s.ret
            out.append(ret_state)
    return out or [state]


# ---------------------------------------------------------------------------
# PathExtractor: symbolic execution with control flow & loop summaries.


class PathExtractor:
    """Symbolic executor with full LLBC control flow and fail-closed loop summaries."""

    def __init__(self, program):
        self.p = program
        self.globals = {}
        self._loop_counter = 0

    def _place(self, place, frame, state):
        kind = place["kind"]
        if "Local" in kind:
            index = kind["Local"]
            if index not in frame.locals:
                frame.locals[index] = state.alloc()
            return frame.locals[index], []
        if "Global" in kind:
            gid = kind["Global"]["id"]
            return state.alloc(self._global(gid)), []
        if "Projection" in kind:
            base, proj = kind["Projection"]
            cell, path = self._place(base, frame, state)
            if proj == "Deref" or (isinstance(proj, dict) and "Deref" in proj):
                term = self._read_path(state, cell, path)
                if isinstance(term, dict) and "ref" in term:
                    return term["ref"][0], list(term["ref"][1])
                return cell, path
            if isinstance(proj, dict) and "Field" in proj:
                kind_, index = proj["Field"]
                name = self._field_name(base, kind_, index)
                return cell, path + [name]
            if isinstance(proj, dict) and "PtrMetadata" in proj:
                return cell, path + ["#meta"]
        raise Unsupported(f"place {json.dumps(kind)[:80]}")

    def _field_name(self, base, kind_, index):
        ty = self.p.ty(base.get("ty"))
        if isinstance(kind_, dict) and "Adt" in kind_:
            adt, variant = kind_["Adt"]
            _, names = self.p.variant(adt, variant or 0)
            if index < len(names):
                return names[index]
        adt = self.p.adt(ty) if ty is not None else None
        if adt is not None:
            _, names = self.p.variant(adt, 0)
            if index < len(names):
                return names[index]
        return str(index)

    def _read_path(self, state, cell, path, _seen=None):
        seen = set() if _seen is None else _seen
        key = (cell, tuple(path))
        if key in seen:
            return _opaque("ref_cycle")
        seen.add(key)
        term = state.memory.get(cell)
        for field in path:
            if isinstance(term, dict) and "ref" in term:
                term = self._read_path(state, term["ref"][0], list(term["ref"][1]), seen)
            term = _get(term, field)
        return term

    def _read(self, place, frame, state):
        cell, path = self._place(place, frame, state)
        return self._read_path(state, cell, path)

    def _write(self, place, term, frame, state):
        cell, path = self._place(place, frame, state)
        state.memory[cell] = _set(state.memory.get(cell), path, term)
        state.modified_cells.add(cell)

    def _deref(self, term, state):
        seen = set()
        while isinstance(term, dict) and "ref" in term:
            key = (term["ref"][0], tuple(term["ref"][1]))
            if key in seen:
                return _opaque("ref_cycle")
            seen.add(key)
            term = self._read_path(state, term["ref"][0], list(term["ref"][1]), seen)
        return term

    def _const(self, const):
        if isinstance(const, dict) and "Deduplicated" in const:
            const = self.p.consts.get(const["Deduplicated"])
        elif isinstance(const, dict) and "Value" in const:
            const = const["Value"][1]
        if isinstance(const, list) and const:
            kind = const[0]
            if isinstance(kind, dict) and ("Integer" in kind or "Bool" in kind):
                kind = {"Literal": {"Scalar": kind["Integer"]} if "Integer" in kind else {"Bool": kind["Bool"]}}
            if isinstance(kind, dict) and "Literal" in kind:
                lit = kind["Literal"]
                if "Scalar" in lit:
                    scalar = lit["Scalar"]
                    if isinstance(scalar, dict) and "Integer" in scalar:
                        scalar = scalar["Integer"]
                    for sign in ("Signed", "Unsigned"):
                        if isinstance(scalar, dict) and sign in scalar:
                            return {"const": int(scalar[sign][1]), "ty": scalar[sign][0]}
                if "Bool" in lit:
                    return {"const": bool(lit["Bool"]), "ty": "bool"}
                return {"const": json.dumps(lit)[:60]}
            if isinstance(kind, dict) and "Adt" in kind:
                variant, ops = kind["Adt"]
                adt = self.p.adt(const[1])
                name, names = self.p.variant(adt, variant or 0) if adt is not None else (None, [])
                fields = {names[k] if k < len(names) else str(k): self._const(o) for k, o in enumerate(ops)}
                return {"ctor": self.p.type_names.get(adt, "?"), "variant": name, "fields": fields}
            if isinstance(kind, dict) and "Ref" in kind:
                inner = kind["Ref"][0] if isinstance(kind["Ref"], list) else kind["Ref"]
                return self._const(inner)
        if isinstance(const, dict) and "Literal" in const:
            return self._const([const, None])
        return _opaque("constant")

    def _operand(self, operand, frame, state):
        if "Copy" in operand or "Move" in operand or "Read" in operand:
            place = operand.get("Copy") or operand.get("Move") or operand.get("Read")
            if isinstance(place, list):
                place = place[0]
            return self._read(place, frame, state)
        if "Const" in operand:
            return self._const(operand["Const"])
        return _opaque("operand")

    def _rvalue(self, rvalue, frame, state):
        tag = next(iter(rvalue))
        value = rvalue[tag]
        if tag == "Use":
            return self._operand(value[0] if isinstance(value, list) else value, frame, state)
        if tag == "Ref":
            place = value["place"] if isinstance(value, dict) else value[0]
            cell, path = self._place(place, frame, state)
            borrow = value.get("kind") if isinstance(value, dict) else (value[1] if len(value) > 1 else None)
            return {"ref": [cell, path], "mut": borrow not in ("Shared", "Shallow", None)}
        if tag in ("BinaryOp", "CheckedBinaryOp"):
            op, left, right = value
            mode = None
            if isinstance(op, dict):
                (op, mode), = op.items()
            return {
                "op": op.lower(),
                "args": [self._deref(self._operand(left, frame, state), state),
                         self._deref(self._operand(right, frame, state), state)],
                "overflow": (mode or "wrap").lower(),
            }
        if tag == "UnaryOp":
            op, arg = value
            op = next(iter(op)) if isinstance(op, dict) else op
            return {"op": str(op).lower(), "args": [self._deref(self._operand(arg, frame, state), state)]}
        if tag == "Aggregate":
            kind, operands = value
            terms = [self._operand(o, frame, state) for o in operands]
            if isinstance(kind, dict) and "Adt" in kind:
                ref, variant, _ = kind["Adt"]
                adt = ref.get("id") if isinstance(ref, dict) else None
                if (ref or {}).get("builtin") == "Tuple" or adt is None:
                    return {"ctor": "tuple", "variant": None, "fields": {str(k): t for k, t in enumerate(terms)}}
                name, names = self.p.variant(adt, variant or 0)
                return {
                    "ctor": self.p.type_names.get(adt, "?"),
                    "variant": name,
                    "fields": {names[k] if k < len(names) else str(k): t for k, t in enumerate(terms)},
                }
            return {"ctor": "array", "variant": None, "fields": {str(k): t for k, t in enumerate(terms)}}
        if tag == "Discriminant":
            place = value[0] if isinstance(value, list) else value
            return {"discriminant": self._deref(self._read(place, frame, state), state)}
        return _opaque(f"rvalue {tag}")

    def _global(self, gid):
        if gid in self.globals:
            return self.globals[gid]
        self.globals[gid] = _opaque("global")
        decl = self.p.globals.get(gid)
        value = decl.get("value") if decl else None
        call = None
        if isinstance(value, dict) and "Value" in value:
            payload = value["Value"][1]
            if isinstance(payload, list) and payload and isinstance(payload[0], dict) and "Call" in payload[0]:
                call = payload[0]["Call"][0].get("kind", {}).get("Fun")
        if isinstance(call, int) and self.p.body(call) is not None:
            states = self._call_function(call, [], State(), 0, [])
            done = [s for s in states if s.outcome == "return"]
            if len(done) == 1:
                term = self._deref(done[0].ret, done[0])
                self.globals[gid] = _close(term, done[0])
        return self.globals[gid]

    def _block(self, block, frame, states, depth, stack):
        for statement in block["statements"]:
            running = [s for s in states if s.outcome is None]
            if not running:
                break
            out = [s for s in states if s.outcome is not None]
            for state in running:
                out.extend(self._statement(statement, frame, state, depth, stack))
            if len(out) > MAX_STATES:
                raise Unsupported("too many paths")
            states = out
        return states

    def _statement(self, statement, frame, state, depth, stack):
        kind = statement["kind"]
        tag = next(iter(kind)) if isinstance(kind, dict) else kind
        if tag in ("StorageLive", "StorageDead", "Borrowck", "Nop", "Drop", "UnwindResume",
                   "UnwindTerminate", "SetDiscriminant", "Deinit", "PlaceMention"):
            return [state]
        if tag == "Assign":
            place, rvalue = kind["Assign"]
            self._write(place, self._rvalue(rvalue, frame, state), frame, state)
            return [state]
        if tag == "Call":
            call = kind["Call"]
            inner = call.get("call", call)
            return self._call(inner, call["dest"], frame, state, depth, stack)
        if tag == "Return":
            state.outcome = "return"
            return [state]
        if tag in ("Panic", "Abort", "UndefinedBehavior"):
            state.outcome = "panic"
            return [state]
        if tag == "Assert":
            return self._assert(kind["Assert"]["assert"], frame, state)
        if tag == "Switch":
            return self._switch(kind["Switch"], frame, state, depth, stack)
        if tag == "Loop":
            return self._loop(kind["Loop"], frame, state, depth, stack)
        if tag == "Break":
            state.outcome = "break"
            state.jump_depth = kind["Break"] if isinstance(kind.get("Break"), int) else 0
            return [state]
        if tag == "Continue":
            state.outcome = "continue"
            state.jump_depth = kind["Continue"] if isinstance(kind.get("Continue"), int) else 0
            return [state]
        raise Unsupported(f"statement {tag}")

    def _assert(self, assertion, frame, state):
        return assert_states(assertion, self, frame, state)

    def _switch(self, switch, frame, state, depth, stack):
        data, blocks = switch["data"], switch["branches"]
        scrutinee = data["scrutinee"]
        is_disc = "Discriminant" in scrutinee
        if is_disc:
            term = self._deref(self._read(scrutinee["Discriminant"], frame, state), state)
            subject = {"discriminant": term}
        else:
            operand = scrutinee.get("Value", scrutinee) if isinstance(scrutinee, dict) else scrutinee
            term = self._deref(self._operand(operand, frame, state), state)
            subject = term
        cases = [(self._case(value), index) for value, index in data["branches"]]
        if is_disc and isinstance(term, dict) and "try_branch" in term:
            out = []
            for idx, branch, cf_term in _try_switch_arms(term, cases, state):
                if cf_term is not None:
                    self._write(scrutinee["Discriminant"], cf_term, frame, branch)
                out.extend(self._block(blocks[idx], frame, [branch], depth, stack))
            return out
        known = _known_variant(term) if is_disc else _known_value(term)
        taken = [c for c, _ in cases]
        arms = list(cases)
        if data.get("fallback") is not None:
            arms.append((None, data["fallback"]))
        out = []
        for case, index in arms:
            if known is not None:
                if (case is None and known in taken) or (case is not None and case != known):
                    continue
            branch = state.fork() if len(arms) > 1 else state
            if known is None:
                if case is None:
                    branch.conditions.append({"term": subject, "not_in": taken})
                else:
                    branch.conditions.append({"term": subject, "equals": case})
            out.extend(self._block(blocks[index], frame, [branch], depth, stack))
        return out

    def _case(self, value):
        if isinstance(value, dict) and "Value" in value:
            value = value["Value"][1]
        elif isinstance(value, dict) and "Deduplicated" in value:
            value = self.p.consts.get(value["Deduplicated"])
        if isinstance(value, list) and value:
            head = value[0]
            if isinstance(head, dict) and "Discriminant" in head:
                adt, variant = head["Discriminant"]
                name, _ = self.p.variant(adt["id"], variant)
                return name if name is not None else variant
            if isinstance(head, dict) and "Literal" in head:
                term = self._const([head, value[1]])
                return term.get("const")
        return json.dumps(value)[:40]

    def _loop(self, loop_block, frame, state, depth, stack):
        """Analyze one loop body and either summarize (if storage-write-free) or fail closed."""
        return summarize_loop(loop_block, frame, state, self, depth, stack)

    def _call(self, call, dest, frame, state, depth, stack):
        fid = self.p.callee(call["func"])
        args = [self._operand(a, frame, state) for a in call["args"]]
        if fid is None:
            state.effects.append({"effect": "opaque", "reason": "unresolved call", "may_write": True})
            self._write(dest, _opaque("unresolved call"), frame, state)
            return [state]
        path = self.p.paths.get(fid, "")
        try_val = handle_try_call(path, [self._deref(a, state) for a in args])
        if try_val is not None:
            self._write(dest, try_val, frame, state)
            return [state]
        res_val = handle_from_residual(path, [self._deref(a, state) for a in args])
        if res_val is not None:
            self._write(dest, res_val, frame, state)
            return [state]
        unwrap_kind = is_unwrap_call(path)
        if unwrap_kind is not None:
            arg = self._deref(args[0], state) if args else _opaque("unwrap")
            out = []
            for tag, branch, val in _unwrap_fork(unwrap_kind, arg, state):
                if tag == "ok":
                    self._write(dest, val, frame, branch)
                out.append(branch)
            return out
        sdk = self._sdk(path, args, state)
        if sdk is not None:
            kind, value = sdk
            if kind == "panic":
                state.outcome = "panic"
                return [state]
            self._write(dest, value, frame, state)
            return [state]
        if self.p.local(fid) and self.p.body(fid) is not None:
            if depth >= MAX_DEPTH or fid in stack:
                state.effects.append({
                    "effect": "opaque",
                    "reason": f"recursion or depth at {path}",
                    "may_write": True,
                    "callee": path,
                })
                self._write(dest, _opaque("recursion"), frame, state)
                return [state]
            out = []
            for done in self._call_function(fid, args, state, depth + 1, stack + [fid]):
                if done.outcome == "return":
                    done.outcome = None
                    self._write(dest, done.ret, frame, done)
                out.append(done)
            return out
        if any(path.startswith(m) for m in _EFFECTFUL):
            state.effects.append({
                "effect": "opaque",
                "reason": f"unrecognized SDK call {path}",
                "may_write": True,
                "callee": path,
            })
        values = [self._deref(a, state) for a in args]
        if args and any(path.endswith(s) for s in _IDENTITY):
            value = values[0]
        else:
            value = {"call": path, "args": values}
        for k, arg in enumerate(args):
            if isinstance(arg, dict) and arg.get("ref") and arg.get("mut"):
                cell, at = arg["ref"]
                state.memory[cell] = _set(
                    state.memory.get(cell), list(at), {"call": path, "args": values, "mutated": k}
                )
                state.modified_cells.add(cell)
        self._write(dest, value, frame, state)
        return [state]

    def _call_function(self, fid, args, state, depth, stack):
        body = self.p.body(fid)
        frame = Frame(fid, {})
        frame.locals[0] = state.alloc()
        for k, arg in enumerate(args, 1):
            frame.locals[k] = state.alloc(arg)
        states = self._block(body["body"], frame, [state], depth, stack)
        for s in states:
            if s.outcome in ("return", None):
                s.outcome = "return"
                s.ret = s.memory.get(frame.locals[0])
        return states

    def _sdk(self, path, args, state):
        args = [self._deref(a, state) for a in args]
        if path == _ENV_STORAGE:
            return "value", {"handle": "storage"}
        if path in _HANDLES:
            return "value", {"handle": _HANDLES[path]}
        if path == _ENV_EVENTS:
            return "value", {"handle": "events"}
        for prefix, durability in _DURABILITY.items():
            if path.startswith(prefix + "::"):
                op = path[len(prefix) + 2:]
                if op in ("get", "has"):
                    effect = {"effect": "read", "op": op, "durability": durability, "key": args[1],
                              "id": len(state.effects)}
                    state.effects.append(effect)
                    return "value", {"read": effect["id"]}
                if op in ("set", "remove"):
                    effect = {"effect": "write", "op": op, "durability": durability, "key": args[1]}
                    if op == "set":
                        effect["value"] = args[2]
                    state.effects.append(effect)
                    return "value", {"ctor": "tuple", "variant": None, "fields": {}}
                if op in ("extend_ttl", "bump"):
                    state.effects.append({
                        "effect": "ttl",
                        "durability": durability,
                        "key": args[1] if durability != "instance" else None,
                        "args": args[2:] if durability != "instance" else args[1:],
                    })
                    return "value", {"ctor": "tuple", "variant": None, "fields": {}}
                state.effects.append({
                    "effect": "opaque",
                    "reason": f"storage operation {op}",
                    "may_write": True,
                    "callee": path,
                })
                return "value", _opaque(f"storage {op}")
        for client in _TOKEN_CLIENTS:
            if path.startswith(client + "::"):
                op = path[len(client) + 2:]
                if op == "new":
                    return "value", {"token_client": args[1] if len(args) > 1 else _opaque("client")}
                if op in _TOKEN_METHODS:
                    token = (args[0] or {}).get("token_client") if isinstance(args[0], dict) else None
                    effect = {"effect": "token", "method": op, "token": token or _opaque("client"),
                              "args": args[1:], "id": len(state.effects)}
                    state.effects.append(effect)
                    return "value", {"token_result": effect["id"]}
        if path in (_ENV + "invoke_contract", _ENV + "try_invoke_contract"):
            effect = {
                "effect": "external_call",
                "contract": args[1] if len(args) > 1 else None,
                "function": args[2] if len(args) > 2 else None,
                "args": args[3:],
                "id": len(state.effects),
                "fallible": path.endswith("try_invoke_contract"),
            }
            state.effects.append(effect)
            return "value", {"external_result": effect["id"]}
        if path.startswith(_ADDRESS + "require_auth"):
            state.effects.append({"effect": "auth", "address": args[0], "args": args[1:]})
            return "value", {"ctor": "tuple", "variant": None, "fields": {}}
        if path == _EVENTS:
            state.effects.append({
                "effect": "event",
                "topics": args[1] if len(args) > 1 else None,
                "data": args[2] if len(args) > 2 else None,
            })
            return "value", {"ctor": "tuple", "variant": None, "fields": {}}
        if any(path.startswith(p) for p in _PANICS):
            return "panic", None
        return None


def _effect_may_write(eff):
    kind = eff.get("effect")
    if kind in ("write", "token", "external_call", "auth"):
        return True
    if kind == "opaque" and eff.get("may_write", True):
        return True
    return False


def _params(program, fid):
    body = program.body(fid)
    count = body["locals"]["arg_count"]
    return [
        local.get("name") or f"arg{local['index']}"
        for local in body["locals"]["locals"][1:count + 1]
    ]


def enumerate_paths(program, fid):
    """Enumerate control-flow paths for one LLBC endpoint function."""
    extractor = PathExtractor(program)
    params = _params(program, fid)
    state = State()
    args = [{"arg": name} for name in params]
    try:
        states = extractor._call_function(fid, args, state, 0, [fid])
    except Unsupported as error:
        return dict(
            root=dict(def_id=fid, llbc_path=program.paths.get(fid)),
            params=params,
            status="unsupported",
            issues=[str(error)],
            paths=None,
        )
    paths, panics = [], 0
    for s in states:
        outcome = classify_outcome(s)
        if outcome == "panic":
            panics += 1
            continue
        effects = [_close(e, s) for e in s.effects]
        paths.append(dict(
            conditions=[_close(c, s) for c in s.conditions],
            effects=effects,
            result=_close(s.ret, s),
            outcome=outcome,
        ))
    issues = sorted({e["reason"] for p in paths for e in p["effects"] if e.get("effect") == "opaque"})
    status = "extracted" if len(paths) <= MAX_PATHS else "too_many_paths"
    if status == "too_many_paths":
        issues = sorted(set(issues) | {"more than 16 paths"})
    for k, p in enumerate(paths):
        p["index"] = k
    return dict(
        root=dict(def_id=fid, llbc_path=program.paths.get(fid)),
        params=params,
        status=status,
        issues=issues,
        panicking_paths=panics,
        paths=paths if status == "extracted" else None,
    )
