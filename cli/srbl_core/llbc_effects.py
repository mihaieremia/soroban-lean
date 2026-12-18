"""Endpoint effects derived from the pinned native Charon LLBC (SPEC: srbl-llbc-effects-v1).

The extractor symbolically executes each endpoint's LLBC body: local functions
and closures are inlined, SDK calls are recognized only by their exact
impl-qualified LLBC paths (`SDK`), and every branch forks a path. Values are
terms over endpoint parameters, constants and earlier storage reads. Anything
unrecognized becomes an Opaque term or effect with a reason; nothing is guessed.
"""
import copy
import hashlib
import json
import re
import time
from pathlib import Path

from . import diverging_calls, effect_records, extraction, llbc_paths
from .evidence import fingerprint
from .llbc_paths import (
    Unsupported,
    _close,
    _get,
    _known_value,
    _known_variant,
    _opaque,
    _set,
    _walk,
)

FORMAT = "srbl-llbc-effects-v2"
MAX_PATHS = 256
MAX_STATES = 8192
MAX_DEPTH = 16
MAX_STEPS = 80_000
MAX_ENDPOINT_SECONDS = 12.0


def _freeze(x, _memo=None, _active=None):
    """Canonical DAG-memoized structural digest without arbitrary truncation."""
    if _memo is None:
        _memo = {}
        _active = set()
    oid = id(x)
    if oid in _memo:
        return _memo[oid]
    if oid in _active:
        return "<cycle>"
    if isinstance(x, dict):
        _active.add(oid)
        h = hashlib.sha256(b"dict:")
        h.update(f"{len(x)}:".encode())
        items = sorted(x.items(), key=lambda kv: (type(kv[0]).__name__, str(kv[0])))
        for k, v in items:
            h.update(_freeze(k, _memo, _active).encode())
            h.update(b":")
            h.update(_freeze(v, _memo, _active).encode())
            h.update(b";")
        _active.remove(oid)
        res = "D:" + h.hexdigest()
        _memo[oid] = res
        return res
    if isinstance(x, (list, tuple)):
        _active.add(oid)
        tag = b"list:" if isinstance(x, list) else b"tuple:"
        h = hashlib.sha256(tag)
        h.update(f"{len(x)}:".encode())
        for v in x:
            h.update(_freeze(v, _memo, _active).encode())
            h.update(b",")
        _active.remove(oid)
        res = ("L:" if isinstance(x, list) else "T:") + h.hexdigest()
        _memo[oid] = res
        return res
    if isinstance(x, (set, frozenset)):
        _active.add(oid)
        h = hashlib.sha256(b"set:")
        for v in sorted(_freeze(elem, _memo, _active) for elem in x):
            h.update(v.encode())
            h.update(b",")
        _active.remove(oid)
        res = "S:" + h.hexdigest()
        _memo[oid] = res
        return res
    return f"V:{type(x).__name__}:{repr(x)}"


def _term_size(x, limit=96):
    stack = [x]
    count = 0
    while stack:
        item = stack.pop()
        count += 1
        if count > limit:
            return count
        if isinstance(item, dict):
            stack.extend(item.values())
        elif isinstance(item, (list, tuple)):
            stack.extend(item)
    return count


def _dedup_states(states, locals_map=None, min_len=64):
    """Deduplicate states that have identical outcome, return, effects, and locals."""
    if len(states) <= min_len:
        return states
    deduped, seen = [], set()
    for s in states:
        loc = {k: _close(s.memory.get(c), s) for k, c in locals_map.items()} if locals_map else None
        key = _freeze((
            s.outcome,
            _close(s.ret, s),
            [_close(e, s) for e in s.effects],
            loc,
        ))
        if key not in seen:
            seen.add(key)
            deduped.append(s)
    return deduped


# ---------------------------------------------------------------------------
# SDK table: exact LLBC callee paths (impl self types rendered by name).

_STORAGE = "soroban_sdk::storage::"
_DURABILITY = {_STORAGE + "{soroban_sdk::storage::Persistent}": "persistent",
               _STORAGE + "{soroban_sdk::storage::Temporary}": "temporary",
               _STORAGE + "{soroban_sdk::storage::Instance}": "instance",
               _STORAGE + "persistent::{soroban_sdk::storage::persistent::Persistent}": "persistent",
               _STORAGE + "temporary::{soroban_sdk::storage::temporary::Temporary}": "temporary",
               _STORAGE + "instance::{soroban_sdk::storage::instance::Instance}": "instance"}
_HANDLES = {
    **{_STORAGE + "{soroban_sdk::storage::Storage}::" + d: d for d in ("persistent", "temporary", "instance")},
    **{_STORAGE + "storage::{soroban_sdk::storage::Storage}::" + d: d for d in ("persistent", "temporary", "instance")},
}
_STORAGE_MAX_TTL = _STORAGE + "{soroban_sdk::storage::Storage}::max_ttl"
_ENV = "soroban_sdk::env::{soroban_sdk::env::Env}::"
_ENV_STORAGE = _ENV + "storage"
_ENV_EVENTS = "soroban_sdk::env::{soroban_sdk::env::Env}::events"
_ENV_HANDLES = {_ENV + h: h for h in ("ledger", "crypto", "logs", "deployer", "prng")}
_TOKEN_CLIENTS = ("soroban_sdk::token::{soroban_sdk::token::TokenClient}",
                  "soroban_sdk::token::{soroban_sdk::token::Client}",
                  "soroban_sdk::token::{soroban_sdk::token::StellarAssetClient}")
_TOKEN_METHODS = ("transfer", "transfer_from", "approve", "balance", "allowance", "spendable_balance",
                  "burn", "burn_from", "mint", "decimals", "name", "symbol",
                  "admin", "set_admin", "authorized", "set_authorized", "clawback", "trust")
_ADDRESS = "soroban_sdk::address::{soroban_sdk::address::Address}::"
_EVENTS = "soroban_sdk::events::{soroban_sdk::events::Events}::publish"
_EVENTS_PUBLISH_EVENT = "soroban_sdk::events::{soroban_sdk::events::Events}::publish_event"
_EVENT_TRAIT_PUBLISH = "soroban_sdk::events::Event::publish"
_DEPLOY = "soroban_sdk::deploy::"
_DEPLOY_BUILDERS = (_DEPLOY + "{soroban_sdk::deploy::Deployer}::with_current_contract",
                    _DEPLOY + "{soroban_sdk::deploy::Deployer}::with_address",
                    _DEPLOY + "{soroban_sdk::deploy::Deployer}::with_stellar_asset",
                    _DEPLOY + "{soroban_sdk::deploy::DeployerWithAddress}::deployed_address",
                    _DEPLOY + "{soroban_sdk::deploy::DeployerWithAsset}::deployed_address")
_DEPLOY_OPS = (_DEPLOY + "{soroban_sdk::deploy::Deployer}::update_current_contract",
               _DEPLOY + "{soroban_sdk::deploy::Deployer}::update_current_contract_wasm",
               _DEPLOY + "{soroban_sdk::deploy::DeployerWithAddress}::deploy_contract",
               _DEPLOY + "{soroban_sdk::deploy::DeployerWithAddress}::deploy_v2",
               _DEPLOY + "{soroban_sdk::deploy::DeployerWithAddress}::deploy",
               _DEPLOY + "{soroban_sdk::deploy::DeployerWithAsset}::deploy")
_MAP = "soroban_sdk::map::{soroban_sdk::map::Map}::"
_FN_TRAITS = ("core::ops::function::FnOnce::call_once",
              "core::ops::function::FnMut::call_mut",
              "core::ops::function::Fn::call")
_IDENTITY = ("::clone", "::into_val", "::from_val", "::into", "::from", "::to_owned", "::borrow", "::deref")
_UNWRAPS = {"unwrap": "unwrap", "expect": "expect", "unwrap_optimized": "unwrap",
            "unwrap_or": "unwrap_or", "unwrap_or_default": "unwrap_or", "unwrap_or_else": "unwrap_or_else"}
# Host modules whose calls change state or reach other contracts. A call into one that the
# table above does not recognize is an opaque effect that may write.
_EFFECTFUL = ("soroban_sdk::storage::", "soroban_sdk::events::", "soroban_sdk::token::",
              "soroban_sdk::deploy::", "soroban_sdk::prng::",
              "soroban_sdk::env::{soroban_sdk::env::Env}::invoke_contract",
              "soroban_sdk::env::{soroban_sdk::env::Env}::try_invoke_contract",
              "soroban_sdk::address::{soroban_sdk::address::Address}::require_auth",
              "soroban_sdk::env::internal::", "soroban_env_host::", "soroban_env_common::env::")
_PANICS = ("core::panicking::", "soroban_sdk::env::{soroban_sdk::env::Env}::panic_with_error",
           "std::panicking::", "core::panic",
           "core::result::unwrap_failed", "core::option::unwrap_failed")


class _Program:
    """The pinned LLBC of one package: declarations, names and constant tables."""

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
        self.closure_types = {k: t for k, t in self.types.items()
                              if isinstance(t.get("src"), dict) and "Closure" in t["src"]}
        self.type_names = {i: "::".join(p["Ident"][0] for p in t["item_meta"]["name"] if "Ident" in p)
                           for i, t in self.types.items()}
        self.funs = {f["def_id"]: f for f in filter(None, data["fun_decls"])}
        self.globals = {g["def_id"]: g for g in filter(None, data.get("global_decls", []))}
        self.impls = {t["def_id"]: t for t in filter(None, data.get("trait_impls", []))}
        trait_selves = {i: (impl["impl_trait"]["generics"]["types"] or [None])[0] for i, impl in self.impls.items()}
        self.paths = {i: extraction.item_path(f["item_meta"]["name"], self.type_names, self.table, trait_selves)
                      for i, f in self.funs.items()}
        self.refs = {}
        for node in _walk(data):
            value = node.get("Value")
            if (isinstance(value, list) and len(value) == 2 and isinstance(value[1], dict)
                    and "trait_decl_ref" in value[1] and "kind" in value[1]):
                self.refs.setdefault(value[0], value[1])

    def body(self, fid):
        fun = self.funs.get(fid)
        if fun and isinstance(fun["body"], dict) and "Structured" in fun["body"]:
            return fun["body"]["Structured"]
        return None

    def local(self, fid):
        return bool(self.funs.get(fid, {}).get("item_meta", {}).get("is_local"))

    def callee(self, func):
        """The def_id a call targets, resolving trait methods through their impls."""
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
                if impl and isinstance(index, str):
                    for name, method in impl.get("methods", []) if impl and isinstance(impl.get("methods"), dict) else []:
                        pass
        return None

    def ty(self, node):
        return extraction._ty(node, self.table)

    def ty_str(self, node):
        """Render a Charon Ty to a concise Rust/ABI type string, or None."""
        ty = self.ty(node)
        if isinstance(ty, str) and re.fullmatch(r"[IU](?:8|16|32|64|128)", ty):
            return ty.lower()
        if not isinstance(ty, dict):
            return None
        if "Signed" in ty or "Unsigned" in ty or "Int" in ty or "UInt" in ty:
            int_ty = ty.get("Signed") or ty.get("Unsigned") or ty.get("Int") or ty.get("UInt") or ""
            return str(int_ty).lower() or None
        if "Literal" in ty or "Scalar" in ty:
            lit = ty.get("Literal") if "Literal" in ty else ty.get("Scalar")
            if isinstance(lit, dict) and ("Signed" in lit or "Unsigned" in lit):
                int_ty = lit.get("Signed") or lit.get("Unsigned") or ""
                return str(int_ty).lower() or None
            if isinstance(lit, dict) and "Integer" in lit:
                int_ty = lit["Integer"]
                if isinstance(int_ty, dict):
                    int_ty = int_ty.get("Signed") or int_ty.get("Unsigned") or ""
                return str(int_ty).lower() or None
            if lit == "Bool":
                return "bool"
            return None
        if "Ref" in ty:
            ref = ty["Ref"]
            inner = ref[0] if isinstance(ref, list) else ref.get("ty")
            return self.ty_str(inner)
        if "Adt" in ty and isinstance(ty["Adt"], dict):
            adt = ty["Adt"]
            name = self.type_names.get(adt.get("id"), "")
            short = name.rsplit("::", 1)[-1] if name else ""
            g = (adt.get("generics") or {}).get("types") or []
            if short == "Map" and len(g) >= 2:
                k, v = self.ty_str(g[0]), self.ty_str(g[1])
                if k and v:
                    return f"Map<{k},{v}>"
            if short == "Vec" and len(g) >= 1:
                inner = self.ty_str(g[0])
                if inner:
                    return f"Vec<{inner}>"
            if short == "Option" and len(g) >= 1:
                inner = self.ty_str(g[0])
                if inner:
                    return f"Option<{inner}>"
            if short in ("I256", "U256"):
                return short.lower()
            return short or None
        return None

    def record_members(self):
        """Map 'StructName.field' -> type string for all struct types with known field types."""
        members = {}
        for tid, decl in self.types.items():
            kind = decl.get("kind")
            if not (isinstance(kind, dict) and "Struct" in kind):
                continue
            sname = self.type_names.get(tid, "").rsplit("::", 1)[-1]
            if not sname:
                continue
            for f in kind["Struct"]:
                fname = f.get("name")
                ftype = self.ty_str(f.get("ty"))
                if fname and ftype:
                    members[f"{sname}.{fname}"] = ftype
        return members

    def adt(self, ty):
        ty = self.ty(ty)
        adt = ty.get("Adt") if isinstance(ty, dict) else None
        if isinstance(adt, dict) and isinstance(adt.get("id"), int):
            return adt["id"]
        return None

    def variant(self, adt, index):
        """(variant name or None, [field names]) of an ADT."""
        decl = self.types.get(adt)
        kind = decl.get("kind") if decl else None
        if isinstance(kind, dict) and "Enum" in kind:
            v = kind["Enum"][index]
            return v["name"], [f.get("name") or str(k) for k, f in enumerate(v.get("fields", []))]
        if isinstance(kind, dict) and "Struct" in kind:
            return None, [f.get("name") or str(k) for k, f in enumerate(kind["Struct"])]
        return None, []


# ---------------------------------------------------------------------------
# Symbolic state.

class _State:
    def __init__(self):
        self.memory = {}       # cell -> term
        self.cells = 0
        self.effects = []
        self.conditions = []
        self.issues = []
        self.outcome = None    # None (running), "return", "panic", "break", "continue"
        self.jump_depth = 0
        self.ret = None
        self.modified_cells = set()
        self.pc = 0
        self.condition_pcs = []
        self.effect_pcs = []
        self.asserts = []
        self.math_ops = []

    def fork(self):
        other = copy.copy(self)
        other.memory = dict(self.memory)
        other.effects = list(self.effects)
        other.conditions = list(self.conditions)
        other.issues = list(self.issues)
        other.modified_cells = set(self.modified_cells)
        other.condition_pcs = list(self.condition_pcs)
        other.effect_pcs = list(self.effect_pcs)
        other.asserts = list(self.asserts)
        other.math_ops = list(self.math_ops)
        return other

    def alloc(self, term=None):
        self.cells += 1
        self.memory[self.cells] = term
        return self.cells

    def add_condition(self, cond, pc=None, span=None):
        self.conditions.append(cond)
        self.condition_pcs.append({"pc": self.pc if pc is None else pc, "span": span, "cond": cond})

    def add_effect(self, eff, pc=None, span=None):
        self.effects.append(eff)
        self.effect_pcs.append({"pc": self.pc if pc is None else pc, "span": span, "effect": eff})


class _Frame:
    def __init__(self, fid, locals_):
        self.fid = fid
        self.locals = locals_  # index -> cell


class Extractor:
    def __init__(self, program):
        self.p = program
        self.globals = {}
        self._panics = 0
        self._panic_asserts = []
        self._steps = 0
        self._next_deadline_check = 0
        self._deadline = None

    # -- places ---------------------------------------------------------------
    def _place(self, place, frame, state):
        """(cell, [field path]) that a place denotes, following references."""
        kind = place["kind"]
        if "Local" in kind:
            index = kind["Local"]
            if index not in frame.locals:
                frame.locals[index] = state.alloc()
            return frame.locals[index], []
        if "Global" in kind:
            gid = kind["Global"]["id"]
            cell = state.alloc(self._global(gid))
            return cell, []
        if "Projection" in kind:
            base, proj = kind["Projection"]
            cell, path = self._place(base, frame, state)
            if proj == "Deref" or (isinstance(proj, dict) and "Deref" in proj):
                term = self._read_path(state, cell, path)
                if isinstance(term, dict) and "ref" in term:
                    return term["ref"][0], list(term["ref"][1])
                # A reference we do not track: dereferencing it yields the referent term.
                return cell, path
            if isinstance(proj, dict) and "Field" in proj:
                kind_, index = proj["Field"]
                name = self._field_name(base, kind_, index, state)
                return cell, path + [name]
            if isinstance(proj, dict) and "PtrMetadata" in proj:
                return cell, path + ["#meta"]
        raise Unsupported(f"place {json.dumps(kind)[:80]}")

    def _field_name(self, base, kind_, index, state):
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
            term = self._read_path(state, term["ref"][0], list(term["ref"][1]), seen)
        return term

    # -- operands and rvalues -------------------------------------------------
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
            if isinstance(kind, dict) and "FnDef" in kind:
                fid = self.p.callee({"Regular": kind["FnDef"]})
                if fid is not None:
                    return {"fn_def": fid}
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
            op_low = op.lower()
            lhs = self._deref(self._operand(left, frame, state), state)
            rhs = self._deref(self._operand(right, frame, state), state)
            raw_ty = None
            if isinstance(left, dict):
                raw_ty = left.get("ty")
                if raw_ty is None:
                    for ok_k in ("Copy", "Move", "Read", "Const"):
                        ov = left.get(ok_k)
                        if isinstance(ov, dict) and "ty" in ov:
                            raw_ty = ov["ty"]
                            break
            dst_ty = self.p.ty_str(raw_ty)
            if op_low in ("div", "rem", "mul", "add", "sub", "shl", "shr"):
                state.math_ops.append({
                    "op": op_low,
                    "scalar_ty": dst_ty,
                    "overflow": (mode or "wrap").lower(),
                    "args": [lhs, rhs],
                    "pc": state.pc,
                    "span": getattr(state, "_cur_span", None),
                })
            if op_low in ("div", "rem") or (mode and str(mode).lower() in ("checked", "panic")):
                state.asserts.append({
                    "kind": "div" if op_low in ("div", "rem") else "checked_op",
                    "op": op_low,
                    "condition_ir": rhs if op_low in ("div", "rem") else {"op": op_low, "args": [lhs, rhs]},
                    "error_code": None,
                    "pc": state.pc,
                    "span": getattr(state, "_cur_span", None),
                })
            return {"op": op_low, "args": [lhs, rhs],
                    "overflow": (mode or "wrap").lower()}
        if tag == "UnaryOp":
            op, arg = value
            if isinstance(op, dict) and "Cast" in op:
                cast_info = op["Cast"]
                src_raw, dst_raw = None, None
                if isinstance(cast_info, list):
                    src_raw = cast_info[1] if len(cast_info) > 1 else None
                    dst_raw = cast_info[2] if len(cast_info) > 2 else None
                elif isinstance(cast_info, dict):
                    payload = next(iter(cast_info.values()), None)
                    if isinstance(payload, list) and len(payload) >= 2:
                        src_raw, dst_raw = payload[0], payload[1]
                    elif isinstance(payload, dict):
                        src_raw = payload.get("src") or payload.get("from")
                        dst_raw = payload.get("tgt") or payload.get("to") or payload.get("ty")
                src_ty = self.p.ty_str(src_raw) or self.p.ty_str(arg.get("ty") if isinstance(arg, dict) else None)
                dst_ty = self.p.ty_str(dst_raw)
                inner = self._deref(self._operand(arg, frame, state), state)
                state.math_ops.append({
                    "op": "cast",
                    "src_ty": src_ty,
                    "scalar_ty": dst_ty,
                    "args": [inner],
                    "pc": state.pc,
                    "span": getattr(state, "_cur_span", None),
                })
                return {"op": "cast", "src_ty": src_ty, "dst_ty": dst_ty, "args": [inner]}
            op = next(iter(op)) if isinstance(op, dict) else op
            return {"op": str(op).lower(), "args": [self._deref(self._operand(arg, frame, state), state)]}
        if tag == "Cast":
            cast_kind, operand, target_ty = (value[0], value[1], value[2]) if isinstance(value, list) and len(value) >= 3 else (None, value, None)
            inner = self._deref(self._operand(operand, frame, state), state)
            dst_ty = self.p.ty_str(target_ty)
            src_ty = self.p.ty_str(operand.get("ty") if isinstance(operand, dict) else None)
            state.math_ops.append({
                "op": "cast",
                "src_ty": src_ty,
                "scalar_ty": dst_ty,
                "args": [inner],
                "pc": state.pc,
                "span": getattr(state, "_cur_span", None),
            })
            return {"op": "cast", "src_ty": src_ty, "dst_ty": dst_ty, "args": [inner]}
        if tag == "Aggregate":
            kind, operands = value
            terms = [self._operand(o, frame, state) for o in operands]
            if isinstance(kind, dict) and "Adt" in kind:
                ref, variant, _ = kind["Adt"]
                adt = ref.get("id") if isinstance(ref, dict) else None
                if (ref or {}).get("builtin") == "Tuple" or adt is None:
                    return {"ctor": "tuple", "variant": None, "fields": {str(k): t for k, t in enumerate(terms)}}
                if adt in self.p.closure_types:
                    info = self.p.closure_types[adt]["src"]["Closure"]["info"]
                    target_id = (info.get("closure_body") or {}).get("id")
                    return {"closure": target_id, "captures": terms}
                name, names = self.p.variant(adt, variant or 0)
                return {"ctor": self.p.type_names.get(adt, "?"), "variant": name,
                        "fields": {names[k] if k < len(names) else str(k): t for k, t in enumerate(terms)}}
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
        call = decl.get("init") if decl and isinstance(decl.get("init"), int) else None
        if call is None and isinstance(value, dict) and "Value" in value:
            payload = value["Value"][1]
            if isinstance(payload, list) and payload and isinstance(payload[0], dict) and "Call" in payload[0]:
                call = payload[0]["Call"][0].get("kind", {}).get("Fun")
        if isinstance(call, int) and self.p.body(call) is not None:
            states = self._call_function(call, [], _State(), 0, [])
            done = [s for s in states if s.outcome == "return"]
            if len(done) == 1:
                term = self._deref(done[0].ret, done[0])
                self.globals[gid] = _close(term, done[0])
        return self.globals[gid]

    # -- statements -----------------------------------------------------------
    def _block(self, block, frame, states, depth, stack):
        if self._deadline is None:
            self._deadline = time.monotonic() + MAX_ENDPOINT_SECONDS
        for statement in block["statements"]:
            running = [s for s in states if s.outcome is None]
            if not running:
                break
            self._steps += len(running)
            if self._steps > MAX_STEPS:
                raise Unsupported("too many paths")
            if self._steps >= self._next_deadline_check:
                self._next_deadline_check = self._steps + 64
                if time.monotonic() > self._deadline:
                    raise Unsupported("too many paths")
            out = [s for s in states if s.outcome is not None]
            for state in running:
                for res in self._statement(statement, frame, state, depth, stack):
                    if res.outcome == "panic":
                        self._panics += 1
                        for ap in res.asserts:
                            self._panic_asserts.append(_close(ap, res))
                    else:
                        out.append(res)
            if len(out) > len(states) and len(out) > 64:
                out = _dedup_states(out, frame.locals)
            if len(out) > MAX_STATES:
                raise Unsupported("too many paths")
            states = out
        return states

    def _statement(self, statement, frame, state, depth, stack):
        kind = statement["kind"]
        tag = next(iter(kind)) if isinstance(kind, dict) else kind
        state.pc += 1
        cur_span = statement.get("span")
        state._cur_span = cur_span
        if tag in ("StorageLive", "StorageDead", "Borrowck", "Nop", "Drop", "UnwindResume",
                   "UnwindTerminate", "SetDiscriminant", "Deinit", "PlaceMention"):
            return [state]
        if tag == "Assign":
            place, rvalue = kind["Assign"]
            rval = self._rvalue(rvalue, frame, state)
            if isinstance(rval, dict) and rval.get("op") == "cast" and not rval.get("dst_ty"):
                pt = self.p.ty_str(place.get("ty") if isinstance(place, dict) else None)
                if pt:
                    rval["dst_ty"] = pt
                    if state.math_ops and state.math_ops[-1].get("op") == "cast" and not state.math_ops[-1].get("scalar_ty"):
                        state.math_ops[-1]["scalar_ty"] = pt
            self._write(place, rval, frame, state)
            return [state]
        if tag == "Call":
            call = kind["Call"]
            inner = call.get("call", call)
            return self._call(inner, call["dest"], frame, state, depth, stack)
        if tag == "Return":
            state.outcome = "return"
            return [state]
        if tag in ("Panic", "Abort", "UndefinedBehavior", "Diverge"):
            state.asserts.append({"kind": "panic", "condition_ir": None, "error_code": None,
                                  "pc": state.pc, "span": cur_span})
            state.outcome = "panic"
            return [state]
        if tag == "Assert":
            assertion = kind["Assert"]["assert"]
            prev_len = len(state.conditions)
            res_states = llbc_paths.assert_states(assertion, self, frame, state)
            for st in res_states:
                for new_c in st.conditions[prev_len:]:
                    st.condition_pcs.append({"pc": state.pc, "span": cur_span, "cond": new_c})
            if len(res_states) == 2:
                state.asserts.append({"kind": "assert", "condition_ir": res_states[0].conditions[-1] if res_states[0].conditions else None,
                                      "error_code": None, "pc": state.pc, "span": cur_span})
            return res_states
        if tag == "Switch":
            return self._switch(kind["Switch"], frame, state, depth, stack)
        if tag == "Loop":
            if isinstance(kind, dict) and isinstance(kind.get("Loop"), dict) and "statements" in kind["Loop"]:
                return llbc_paths.summarize_loop(kind["Loop"], frame, state, self, depth, stack)
            raise Unsupported("loop")
        if tag in ("Break", "Continue"):
            state.outcome = tag.lower()
            state.jump_depth = kind[tag] if isinstance(kind, dict) and isinstance(kind.get(tag), int) else 0
            return [state]
        raise Unsupported(f"statement {tag}")

    def _merge_diamond(self, out, base_state, base_eff_fp, base_conds, base_cond_len,
                       base_cond_pc_len, base_math_len, base_assert_len, base_cells):
        """Merge pure diamond arms (identical effects, falling through with outcome=None) into `ite` terms."""
        falling = [s for s in out if s.outcome is None]
        if len(falling) < 2:
            return out
        if any(_freeze([_close(e, s) for e in s.effects]) != base_eff_fp for s in falling):
            return out
        exits = [s for s in out if s.outcome is not None]
        merged = falling[0].fork()
        merged.conditions = list(base_conds)
        merged.cells = max(s.cells for s in falling)
        merged.pc = max(s.pc for s in falling)
        seen_c = {fingerprint(c) for c in merged.condition_pcs[:base_cond_pc_len]}
        merged.condition_pcs = list(merged.condition_pcs[:base_cond_pc_len])
        seen_m = {fingerprint(m) for m in merged.math_ops[:base_math_len]}
        merged.math_ops = list(merged.math_ops[:base_math_len])
        seen_a = {fingerprint(a) for a in merged.asserts[:base_assert_len]}
        merged.asserts = list(merged.asserts[:base_assert_len])
        all_cells = set(base_cells)
        for s in falling:
            all_cells.update(s.modified_cells)
            for c in s.condition_pcs[base_cond_pc_len:]:
                cc = _close(c, s)
                fp = fingerprint(cc)
                if fp not in seen_c:
                    seen_c.add(fp)
                    merged.condition_pcs.append(cc)
            for m in s.math_ops[base_math_len:]:
                cm = _close(m, s)
                fp = fingerprint(cm)
                if fp not in seen_m:
                    seen_m.add(fp)
                    merged.math_ops.append(cm)
            for a in s.asserts[base_assert_len:]:
                ca = _close(a, s)
                fp = fingerprint(ca)
                if fp not in seen_a:
                    seen_a.add(fp)
                    merged.asserts.append(ca)

        def _cond_term(conds):
            if not conds:
                return {"opaque": "branch"}
            if len(conds) == 1:
                return conds[0]
            return {"op": "and", "args": list(conds)}

        for cell in sorted(all_cells):
            vals = [_close(s.memory.get(cell), s) for s in falling]
            first_fp = _freeze(vals[0])
            if all(_freeze(v) == first_fp for v in vals[1:]):
                merged.memory[cell] = vals[0]
            else:
                expr = vals[-1]
                for s_i, v_i in reversed(list(zip(falling[:-1], vals[:-1]))):
                    if _term_size(v_i, 64) + _term_size(expr, 64) > 96:
                        expr = {"opaque": "ite_merged"}
                        break
                    cond_expr = _cond_term(s_i.conditions[base_cond_len:])
                    expr = {"ite": cond_expr, "then": v_i, "else": expr}
                merged.memory[cell] = expr
                merged.modified_cells.add(cell)
        if self._deadline is not None and time.monotonic() > self._deadline:
            raise Unsupported("too many paths")
        return [merged] + exits

    def _switch(self, switch, frame, state, depth, stack):
        data, blocks = switch["data"], switch["branches"]
        scrutinee = data["scrutinee"]
        cur_span = getattr(state, "_cur_span", None)
        base_eff_fp = _freeze([_close(e, state) for e in state.effects])
        base_conds = list(state.conditions)
        base_cond_len = len(base_conds)
        base_cond_pc_len = len(state.condition_pcs)
        base_math_len = len(state.math_ops)
        base_assert_len = len(state.asserts)
        base_cells = sorted(state.memory.keys())
        is_disc = "Discriminant" in scrutinee
        if is_disc:
            term = self._deref(self._read(scrutinee["Discriminant"], frame, state), state)
            subject = {"discriminant": term}
        else:
            operand = scrutinee.get("Value", scrutinee) if isinstance(scrutinee, dict) else scrutinee
            term = self._deref(self._operand(operand, frame, state), state)
            subject = term
        cases = []
        for value, index in data["branches"]:
            cases.append((self._case(value), index))
        if is_disc and isinstance(term, dict) and "try_branch" in term:
            out = []
            for idx, branch, cf_term in llbc_paths._try_switch_arms(term, cases, state):
                for new_c in branch.conditions[len(branch.condition_pcs):]:
                    branch.condition_pcs.append({"pc": state.pc, "span": cur_span, "cond": new_c})
                if cf_term is not None:
                    self._write(scrutinee["Discriminant"], cf_term, frame, branch)
                out.extend(self._block(blocks[idx], frame, [branch], depth, stack))
            return self._merge_diamond(
                out, state, base_eff_fp, base_conds, base_cond_len,
                base_cond_pc_len, base_math_len, base_assert_len, base_cells,
            )
        if is_disc and isinstance(term, dict) and (
            ("external_result" in term and term.get("fallible")) or "external_ok" in term
        ):
            # Direct `match env.try_invoke_contract(...)` on Result<Result<T, ConversionError>, Result<E, InvokeError>>
            out = []
            arms = [(c, i) for c, i in cases]
            if data.get("fallback") is not None:
                arms.append((None, data["fallback"]))
            for case, idx in arms:
                branch = state.fork() if len(arms) > 1 else state
                if case in ("Ok", 0):
                    branch.add_condition({"term": subject, "equals": "Ok"}, pc=state.pc, span=cur_span)
                    if "external_result" in term:
                        self._write(scrutinee["Discriminant"], {"external_ok": term["external_result"]}, frame, branch)
                    else:
                        self._write(scrutinee["Discriminant"], {"unwrap": term, "kind": "try_invoke_inner", "external_id": term["external_ok"]}, frame, branch)
                elif case in ("Err", 1) or case is None:
                    branch.add_condition({"term": subject, "equals": "Err"}, pc=state.pc, span=cur_span)
                    eid = term.get("external_result", term.get("external_ok"))
                    self._write(scrutinee["Discriminant"], {"external_err": eid}, frame, branch)
                out.extend(self._block(blocks[idx], frame, [branch], depth, stack))
            return self._merge_diamond(
                out, state, base_eff_fp, base_conds, base_cond_len,
                base_cond_pc_len, base_math_len, base_assert_len, base_cells,
            )
        known = _known_variant(term) if is_disc else _known_value(term)
        out = []
        taken = [c for c, _ in cases]
        arms = [(c, i) for c, i in cases]
        if data.get("fallback") is not None:
            arms.append((None, data["fallback"]))
        for case, index in arms:
            if known is not None:
                if (case is None and known in taken) or (case is not None and case != known):
                    continue
            branch = state.fork() if len(arms) > 1 else state
            if known is None:
                if case is None:
                    branch.add_condition({"term": subject, "not_in": taken}, pc=state.pc, span=cur_span)
                else:
                    branch.add_condition({"term": subject, "equals": case}, pc=state.pc, span=cur_span)
            out.extend(self._block(blocks[index], frame, [branch], depth, stack))
        return self._merge_diamond(
            out, state, base_eff_fp, base_conds, base_cond_len,
            base_cond_pc_len, base_math_len, base_assert_len, base_cells,
        )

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
            if isinstance(head, dict) and "Bool" in head:
                return int(head["Bool"])
            if isinstance(head, dict) and "Integer" in head:
                term = self._const([head, value[1]])
                return term.get("const")
        return json.dumps(value)[:40]

    # -- calls ----------------------------------------------------------------
    def _call(self, call, dest, frame, state, depth, stack):
        fid = self.p.callee(call["func"])
        args = [self._operand(a, frame, state) for a in call["args"]]
        if fid is None or self.p.paths.get(fid, "").startswith(_FN_TRAITS):
            callee_val = self._deref(args[0], state) if args else None
            if isinstance(callee_val, dict) and isinstance(callee_val.get("closure"), int):
                fid = callee_val["closure"]
            elif isinstance(callee_val, dict) and isinstance(callee_val.get("fn_def"), int):
                fid = callee_val["fn_def"]
                if len(args) == 2:
                    tup = self._deref(args[1], state)
                    if isinstance(tup, dict) and tup.get("ctor") == "tuple":
                        args = list((tup.get("fields") or {}).values())
                    else:
                        args = args[1:]
                else:
                    args = args[1:]
        if fid is None:
            state.add_effect({"effect": "opaque", "reason": "unresolved call", "may_write": True})
            self._write(dest, _opaque("unresolved call"), frame, state)
            return [state]
        path = self.p.paths.get(fid, "")
        cur_span = getattr(state, "_cur_span", None)
        derefed = [self._deref(a, state) for a in args]
        try_val = llbc_paths.handle_try_call(path, derefed)
        if try_val is not None:
            self._write(dest, try_val, frame, state)
            return [state]
        res_val = llbc_paths.handle_from_residual(path, derefed)
        if res_val is not None:
            self._write(dest, res_val, frame, state)
            return [state]
        unwrap_kind = llbc_paths.is_unwrap_call(path)
        if unwrap_kind is not None:
            arg = derefed[0] if derefed else _opaque("unwrap")
            if unwrap_kind in ("unwrap", "expect"):
                state.asserts.append({
                    "kind": "unwrap",
                    "op": unwrap_kind,
                    "condition_ir": arg,
                    "error_code": None,
                    "pc": state.pc,
                    "span": cur_span,
                })
            out = []
            for tag, branch, val in llbc_paths._unwrap_fork(unwrap_kind, arg, state):
                if tag == "ok":
                    if unwrap_kind == "unwrap_or" and len(derefed) > 1 and isinstance(val, dict) and "default" not in val:
                        val = dict(val, default=derefed[1])
                    self._write(dest, val, frame, branch)
                for new_c in branch.conditions[len(branch.condition_pcs):]:
                    branch.condition_pcs.append({"pc": state.pc, "span": cur_span, "cond": new_c})
                out.append(branch)
            return out
        sdk = self._sdk(path, args, state, depth, stack,
                        generics=((call["func"].get("Regular") or {}).get("generics") or {}).get("types") or ())
        if sdk is not None:
            kind, value = sdk
            if kind == "panic":
                state.asserts.append({
                    "kind": "panic_with_error" if "panic_with_error" in path else "panic",
                    "condition_ir": derefed[1] if len(derefed) > 1 else None,
                    "error_code": _close(derefed[-1], state) if derefed else None,
                    "pc": state.pc,
                    "span": cur_span,
                })
                state.outcome = "panic"
                return [state]
            self._write(dest, value, frame, state)
            return [state]
        if self.p.local(fid) and self.p.body(fid) is not None:
            if depth >= MAX_DEPTH or fid in stack:
                state.add_effect({"effect": "opaque", "reason": f"recursion or depth at {path}",
                                  "may_write": True, "callee": path})
                self._write(dest, _opaque("recursion"), frame, state)
                return [state]
            out = []
            for done in self._call_function(fid, args, state, depth + 1, stack + [fid]):
                if done.outcome == "return":
                    done.outcome = None
                    self._write(dest, done.ret, frame, done)
                out.append(done)
            return out
        # External, outside the SDK table: a value computed by a named function. A host module
        # with effects that the table does not cover is an opaque, possibly writing, effect.
        if any(path.startswith(m) for m in _EFFECTFUL):
            state.add_effect({"effect": "opaque", "reason": f"unrecognized SDK call {path}",
                              "may_write": True, "callee": path})
        values = [self._deref(a, state) for a in args]
        if "soroban_fixed_point_math::" in path or path.endswith((
            "::checked_add", "::checked_sub", "::checked_mul", "::checked_div",
            "::saturating_add", "::saturating_sub", "::wrapping_add", "::wrapping_sub",
            "::I256::div", "::U256::div", "::I256::mul", "::U256::mul",
            "::try_into", "::try_from",
        )):
            state.math_ops.append({
                "op": path.rsplit("::", 1)[-1],
                "callee": path,
                "args": values,
                "pc": state.pc,
                "span": cur_span,
            })
        if args and any(path.endswith(s) for s in _IDENTITY):
            value = values[0]
        else:
            value = {"call": path, "args": values}
        # A `&mut` argument may be changed by the callee: it becomes the call's term.
        for k, arg in enumerate(args):
            if isinstance(arg, dict) and arg.get("ref") and arg.get("mut"):
                cell, at = arg["ref"]
                state.memory[cell] = _set(state.memory.get(cell), list(at),
                                          {"call": path, "args": values, "mutated": k})
                state.modified_cells.add(cell)
        self._write(dest, value, frame, state)
        return [state]

    def _call_function(self, fid, args, state, depth, stack):
        body = self.p.body(fid)
        frame = _Frame(fid, {})
        frame.locals[0] = state.alloc()
        for k, arg in enumerate(args, 1):
            frame.locals[k] = state.alloc(arg)
        states = self._block(body["body"], frame, [state], depth, stack)
        for s in states:
            if s.outcome in ("return", None):
                s.outcome = "return"
                s.ret = s.memory.get(frame.locals[0])
        if depth > 0:
            arg_locals = {k: frame.locals[k] for k in range(1, len(args) + 1)}
            states = _dedup_states(states, arg_locals, min_len=1)
        return states

    def _sdk(self, path, raw_args, state, depth=0, stack=(), generics=()):
        """(kind, value) for a recognized SDK operation, else None."""
        args = [self._deref(a, state) for a in raw_args]
        if path == _ENV_STORAGE:
            return "value", {"handle": "storage"}
        if path in _HANDLES:
            return "value", {"handle": _HANDLES[path]}
        if path == _STORAGE_MAX_TTL:
            return "value", {"call": path, "args": args}
        if path == _ENV_EVENTS:
            return "value", {"handle": "events"}
        if path in _ENV_HANDLES:
            return "value", {"handle": _ENV_HANDLES[path]}
        if path == _ENV + "current_contract_address":
            return "value", {"current_contract": True}
        if path.startswith(_MAP):
            op = path[len(_MAP):]
            if op == "new":
                return "value", {"map_new": True}
            if op in ("get", "get_unchecked", "try_get", "try_get_unchecked") and len(args) >= 2:
                return "value", {"map_get": args[0], "key": args[1]}
            if op == "contains_key" and len(args) >= 2:
                return "value", {"map_has": args[0], "key": args[1]}
            if op in ("len", "is_empty", "keys", "values"):
                return "value", {"call": path, "args": args}
            if op == "set" and len(args) >= 3:
                updated = {"map_set": args[0], "key": args[1], "value": args[2]}
                if isinstance(raw_args[0], dict) and raw_args[0].get("ref"):
                    cell, at = raw_args[0]["ref"]
                    state.memory[cell] = _set(state.memory.get(cell), list(at), updated)
                    state.modified_cells.add(cell)
                return "value", {"ctor": "tuple", "variant": None, "fields": {}}
            if op in ("remove", "remove_unchecked") and len(args) >= 2:
                updated = {"map_remove": args[0], "key": args[1]}
                if isinstance(raw_args[0], dict) and raw_args[0].get("ref"):
                    cell, at = raw_args[0]["ref"]
                    state.memory[cell] = _set(state.memory.get(cell), list(at), updated)
                    state.modified_cells.add(cell)
                return "value", {"ctor": "tuple", "variant": None, "fields": {}}
        for prefix, durability in _DURABILITY.items():
            if path.startswith(prefix + "::"):
                op = path[len(prefix) + 2:]
                val_ty = self.p.ty_str(generics[1]) if len(generics) >= 2 else None
                if op in ("get", "has"):
                    effect = {"effect": "read", "op": op, "durability": durability, "key": args[1],
                              "id": len(state.effects)}
                    if op == "get" and val_ty:
                        effect["ty"] = val_ty
                    elif op == "has":
                        effect["ty"] = "bool"
                    state.add_effect(effect)
                    return "value", {"read": effect["id"]}
                if op in ("set", "remove"):
                    effect = {"effect": "write", "op": op, "durability": durability, "key": args[1]}
                    if op == "set":
                        effect["value"] = args[2]
                    if val_ty:
                        effect["ty"] = val_ty
                    state.add_effect(effect)
                    return "value", {"ctor": "tuple", "variant": None, "fields": {}}
                if op in ("extend_ttl", "extend_ttl_with_limits", "bump"):
                    state.add_effect({"effect": "ttl", "durability": durability,
                                      "key": args[1] if durability != "instance" else None,
                                      "args": args[2:] if durability != "instance" else args[1:]})
                    return "value", {"ctor": "tuple", "variant": None, "fields": {}}
                if op in ("update", "try_update") and len(args) >= 3:
                    closure = args[2]
                    if isinstance(closure, dict) and isinstance(closure.get("closure"), int):
                        cid = closure["closure"]
                        if depth < MAX_DEPTH and cid not in stack and self.p.body(cid) is not None:
                            read_eff = {"effect": "read", "op": "get", "durability": durability,
                                        "key": args[1], "id": len(state.effects)}
                            state.add_effect(read_eff)
                            done = self._call_function(cid, [closure, {"read": read_eff["id"]}],
                                                       state, depth + 1, list(stack) + [cid])
                            if len(done) == 1 and done[0].outcome in ("return", None):
                                val = self._deref(done[0].ret, done[0])
                                state.add_effect({"effect": "write", "op": "set", "durability": durability,
                                                  "key": args[1], "value": val})
                                return "value", val
                state.add_effect({"effect": "opaque", "reason": f"storage operation {op}",
                                  "may_write": True, "callee": path})
                return "value", _opaque(f"storage {op}")
        for client in _TOKEN_CLIENTS:
            if path.startswith(client + "::"):
                op = path[len(client) + 2:]
                if op == "new":
                    return "value", {"token_client": args[1] if len(args) > 1 else _opaque("client")}
                if op in _TOKEN_METHODS or (op.startswith("try_") and op[4:] in _TOKEN_METHODS):
                    token = (args[0] or {}).get("token_client") if isinstance(args[0], dict) else None
                    effect = {"effect": "token", "method": op, "token": token or _opaque("client"),
                              "args": args[1:], "id": len(state.effects)}
                    state.add_effect(effect)
                    return "value", {"token_result": effect["id"]}
        if path in (_ENV + "invoke_contract", _ENV + "try_invoke_contract"):
            fallible = path.endswith("try_invoke_contract")
            effect = {"effect": "external_call", "contract": args[1] if len(args) > 1 else None,
                      "function": args[2] if len(args) > 2 else None, "args": args[3:], "id": len(state.effects),
                      "fallible": fallible}
            state.add_effect(effect)
            return "value", {"external_result": effect["id"], **({"fallible": True} if fallible else {})}
        if path == _ENV + "authorize_as_current_contract":
            state.add_effect({"effect": "auth", "kind": "authorize_as_current_contract",
                              "address": {"current_contract": True}, "args": args[1:]})
            return "value", {"ctor": "tuple", "variant": None, "fields": {}}
        if path.startswith(_ADDRESS + "require_auth"):
            kind = "require_auth_for_args" if path.endswith("require_auth_for_args") else "require_auth"
            state.add_effect({"effect": "auth", "kind": kind, "address": args[0], "args": args[1:]})
            return "value", {"ctor": "tuple", "variant": None, "fields": {}}
        if (path.startswith(("stellar_access::", "stellar_contract_utils::", "stellar_macros::"))
                and any(tok in path for tok in (
                    "only_owner", "only_admin", "only_role", "only_any_role",
                    "has_role", "has_any_role", "enforce_owner_auth", "enforce_admin_auth",
                    "ensure_role", "when_not_paused", "when_paused",
                ))):
            state.add_effect({"effect": "auth", "kind": "oz_guard", "address": args[0] if args else None,
                              "guard": path.rsplit("::", 1)[-1], "args": args})
            return "value", {"ctor": "tuple", "variant": None, "fields": {}}
        if path == _EVENTS:
            state.add_effect({"effect": "event", "topics": args[1] if len(args) > 1 else None,
                              "data": args[2] if len(args) > 2 else None})
            return "value", {"ctor": "tuple", "variant": None, "fields": {}}
        if path == _EVENTS_PUBLISH_EVENT:
            ev = args[1] if len(args) > 1 else None
            state.add_effect({"effect": "event", "topics": ev, "data": ev})
            return "value", {"ctor": "tuple", "variant": None, "fields": {}}
        if path == _EVENT_TRAIT_PUBLISH:
            ev = args[0] if args else None
            state.add_effect({"effect": "event", "topics": ev, "data": ev})
            return "value", {"ctor": "tuple", "variant": None, "fields": {}}
        if path in _DEPLOY_BUILDERS:
            return "value", {"handle": "deployer_builder", "args": args[1:]}
        if path in _DEPLOY_OPS:
            effect = {"effect": "external_call", "contract": None,
                      "function": path.rsplit("::", 1)[-1], "args": args[1:], "id": len(state.effects),
                      "fallible": False}
            state.add_effect(effect)
            return "value", {"external_result": effect["id"]}
        if path.startswith("soroban_sdk::iter::") and path.endswith("::next"):
            return "value", {"loop_item": "entry"}
        if any(path.startswith(p) for p in _PANICS):
            return "panic", None
        if path.startswith("core::option::") or path.startswith("core::result::"):
            name = path.rsplit("::", 1)[-1]
            if name in _UNWRAPS:
                kind = _UNWRAPS[name]
                term = {"unwrap": args[0], "kind": kind}
                if kind == "unwrap_or" and len(args) > 1:
                    term["default"] = args[1]
                return "value", term
        return None


# ---------------------------------------------------------------------------
# Endpoints.

def _params(program, fid):
    body = program.body(fid)
    if body is None:
        return []
    count = body["locals"]["arg_count"]
    out = []
    for local in body["locals"]["locals"][1:count + 1]:
        out.append(local.get("name") or f"arg{local['index']}")
    return out


def _term_args(node):
    """Collect parameter names referenced anywhere in a closed IR term."""
    found = set()
    for item in _walk(node):
        if isinstance(item, dict) and isinstance(item.get("arg"), str):
            found.add(item["arg"])
    return sorted(found)


def _target_origin(term):
    if not isinstance(term, dict):
        return "computed"
    if "arg" in term:
        return "arg"
    if "read" in term or ("unwrap" in term and isinstance(term["unwrap"], dict) and "read" in term["unwrap"]):
        return "storage"
    if "current_contract" in term:
        return "self"
    if "const" in term:
        return "constant"
    return "computed"


def _is_narrowing_cast(src_ty, dst_ty):
    widths = {"u8": (8, False), "i8": (8, True), "u16": (16, False), "i16": (16, True),
              "u32": (32, False), "i32": (32, True), "u64": (64, False), "i64": (64, True),
              "u128": (128, False), "i128": (128, True), "usize": (64, False), "isize": (64, True)}
    s = widths.get((src_ty or "").lower())
    d = widths.get((dst_ty or "").lower())
    if not s or not d:
        return dst_ty is not None and (dst_ty or "").lower() in widths and (src_ty or "").lower() in widths
    if d[0] < s[0]:
        return True
    if s[1] != d[1]:
        return True
    return False


def _bitwidth_signed(ty):
    low = (ty or "").lower()
    if low.startswith(("i", "u")) and low[1:].isdigit():
        return int(low[1:]), low.startswith("i")
    return None, None


def _build_v2_summary(program, fid, params, states, extra_asserts=()):
    """Build unified v2 effect & parameter-flow summaries across extracted states."""
    body = program.body(fid)
    param_types = {}
    if body is not None:
        count = body["locals"]["arg_count"]
        for idx, local in enumerate(body["locals"]["locals"][1:count + 1]):
            if idx < len(params):
                param_types[params[idx]] = program.ty_str(local.get("ty"))
    storages, events, raw_auths, asserts_panics, math_ops, rounding_sites, external_calls = (
        [], [], [], [], [], [], []
    )
    seen_s, seen_e, seen_a, seen_p, seen_m, seen_r, seen_x = (
        set(), set(), set(), set(), set(), set(), set()
    )
    first_effect_pc = None
    first_auth_pc = None
    cond_entries = []
    seen_cond = set()

    def record_effect_pc(pc):
        nonlocal first_effect_pc
        if isinstance(pc, int) and (first_effect_pc is None or pc < first_effect_pc):
            first_effect_pc = pc

    for s in states:
        is_ok_path = llbc_paths.classify_outcome(s) != "panic"
        for epc in s.effect_pcs:
            if not isinstance(epc, dict):
                continue
            pc = epc.get("pc")
            span = epc.get("span")
            eff = _close(epc.get("effect"), s)
            if not isinstance(eff, dict):
                continue
            kind = eff.get("effect")
            if kind in ("read", "write", "ttl"):
                access = "read" if kind == "read" and eff.get("op") == "get" else (
                    "has" if kind == "read" else (eff.get("op") or "ttl")
                )
                row = dict(
                    durability=eff.get("durability"),
                    key_expr=_key_expr(eff.get("key"), _term_str(eff.get("key"))),
                    type=eff.get("ty"),
                    access=access,
                    extend_ttl=(kind == "ttl"),
                    pc=pc,
                    span=span,
                )
                fp = fingerprint(row)
                if fp not in seen_s:
                    seen_s.add(fp)
                    storages.append(row)
                if kind == "write":
                    record_effect_pc(pc)
            elif kind == "event":
                row = dict(topics=eff.get("topics"), data=eff.get("data"), pc=pc, span=span)
                fp = fingerprint(row)
                if fp not in seen_e:
                    seen_e.add(fp)
                    events.append(row)
            elif kind == "auth":
                target_expr = eff.get("address")
                row = dict(
                    kind=eff.get("kind", "require_auth"),
                    target_expr=target_expr,
                    origin=_target_origin(target_expr),
                    bound_args=eff.get("args") or [],
                    pc=pc,
                    span=span,
                )
                fp = fingerprint(row)
                if fp not in seen_a:
                    seen_a.add(fp)
                    raw_auths.append(row)
                if isinstance(pc, int) and (first_auth_pc is None or pc < first_auth_pc):
                    first_auth_pc = pc
            elif kind in ("external_call", "token"):
                record_effect_pc(pc)
                target = eff.get("token") if kind == "token" else eff.get("contract")
                fallible = bool(eff.get("fallible") or (kind == "token" and str(eff.get("method", "")).startswith("try_")))
                ret_handling = "strict"
                if fallible:
                    eid = eff.get("id")
                    checked = any(
                        isinstance(c, dict) and eid is not None and (
                            f'"external_result": {eid}' in json.dumps(c)
                            or f'"external_ok": {eid}' in json.dumps(c)
                        )
                        for c in s.conditions
                    )
                    ret_handling = "checked_try" if checked else "unchecked_ignored_try"
                row = dict(
                    kind=kind,
                    contract=target,
                    function=eff.get("method") if kind == "token" else eff.get("function"),
                    args=eff.get("args") or [],
                    fallible=fallible,
                    target_origin=_target_origin(target),
                    return_handling=ret_handling,
                    pc=pc,
                    span=span,
                )
                fp = fingerprint(row)
                if fp not in seen_x:
                    seen_x.add(fp)
                    external_calls.append(row)

        for ap in s.asserts:
            closed_ap = _close(ap, s)
            if not isinstance(closed_ap, dict):
                continue
            fp = fingerprint(closed_ap)
            if fp not in seen_p:
                seen_p.add(fp)
                asserts_panics.append(closed_ap)
            if closed_ap.get("kind") == "div":
                record_effect_pc(closed_ap.get("pc"))

        for mo in s.math_ops:
            closed_mo = _close(mo, s)
            if not isinstance(closed_mo, dict):
                continue
            op_name = closed_mo.get("op")
            ty = closed_mo.get("scalar_ty")
            bw, signed = _bitwidth_signed(ty)
            entry = dict(closed_mo, bitwidth=bw, signed=signed)
            fp = fingerprint(entry)
            if fp not in seen_m:
                seen_m.add(fp)
                math_ops.append(entry)
            if op_name == "cast" and _is_narrowing_cast(closed_mo.get("src_ty"), ty):
                record_effect_pc(closed_mo.get("pc"))
            if op_name == "div" or (
                isinstance(closed_mo.get("callee"), str)
                and "soroban_fixed_point_math::" in closed_mo["callee"]
                and ("floor" in closed_mo["callee"] or "ceil" in closed_mo["callee"])
            ):
                direction = (
                    "floor" if "floor" in str(closed_mo.get("callee", ""))
                    else ("ceil" if "ceil" in str(closed_mo.get("callee", "")) else "truncate")
                )
                r_entry = dict(
                    op=op_name,
                    callee=closed_mo.get("callee"),
                    scalar_ty=ty,
                    bitwidth=bw,
                    signed=signed,
                    direction=direction,
                    args=closed_mo.get("args") or [],
                    pc=closed_mo.get("pc"),
                    span=closed_mo.get("span"),
                )
                rfp = fingerprint(r_entry)
                if rfp not in seen_r:
                    seen_r.add(rfp)
                    rounding_sites.append(r_entry)

        if is_ok_path:
            for ce in s.condition_pcs:
                closed_c = _close(ce, s)
                if not isinstance(closed_c, dict):
                    continue
                cfp = fingerprint(closed_c)
                if cfp not in seen_cond:
                    seen_cond.add(cfp)
                    cond_entries.append(closed_c)

    for ap in extra_asserts:
        if not isinstance(ap, dict):
            continue
        fp = fingerprint(ap)
        if fp not in seen_p:
            seen_p.add(fp)
            asserts_panics.append(ap)
        if ap.get("kind") == "div":
            record_effect_pc(ap.get("pc"))

    authorizations = [
        dict(a, before_first_effect=(first_effect_pc is None or (isinstance(a.get("pc"), int) and a["pc"] < first_effect_pc)))
        for a in raw_auths
    ]

    param_summary = {}
    for pname in params:
        if pname in ("env", "e"):
            continue
        p_guards = []
        for ce in cond_entries:
            cond = ce.get("cond") or {}
            if pname in _term_args(cond):
                pc = ce.get("pc")
                order = (
                    "post_effect_late" if (first_effect_pc is not None and isinstance(pc, int) and pc >= first_effect_pc)
                    else ("post_auth_pre_effect" if (first_auth_pc is not None and isinstance(pc, int) and pc >= first_auth_pc)
                          else "pre_auth")
                )
                p_guards.append(dict(
                    pc=pc,
                    order=order,
                    before_first_effect=(first_effect_pc is None or (isinstance(pc, int) and pc < first_effect_pc)),
                    condition=cond,
                    span=ce.get("span"),
                ))
        div_uses = [
            dict(pc=mo.get("pc"), op=mo.get("op"), span=mo.get("span"))
            for mo in math_ops
            if mo.get("op") in ("div", "rem") or "div" in str(mo.get("callee", ""))
            if len(mo.get("args") or []) >= 2 and pname in _term_args(mo["args"][-1])
        ]
        casts = [
            dict(pc=mo.get("pc"), src_ty=mo.get("src_ty"), dst_ty=mo.get("scalar_ty"), span=mo.get("span"))
            for mo in math_ops
            if mo.get("op") == "cast" and _is_narrowing_cast(mo.get("src_ty"), mo.get("scalar_ty"))
            and pname in _term_args(mo.get("args"))
        ]
        ext_targets = [
            dict(pc=xc.get("pc"), kind=xc.get("kind"), function=xc.get("function"), span=xc.get("span"))
            for xc in external_calls
            if pname in _term_args(xc.get("contract"))
        ]
        auth_targets = [
            dict(pc=au.get("pc"), kind=au.get("kind"), before_first_effect=au.get("before_first_effect"))
            for au in authorizations
            if pname in _term_args(au.get("target_expr"))
        ]
        writes = [
            dict(pc=st.get("pc"), durability=st.get("durability"), key_expr=st.get("key_expr"))
            for st in storages
            if st.get("access") in ("write", "remove")
        ]
        param_summary[pname] = dict(
            type=param_types.get(pname),
            guards=p_guards,
            div_uses=div_uses,
            casts=casts,
            external_targets=ext_targets,
            auth_targets=auth_targets,
            writes=writes,
        )

    return dict(
        storages=storages,
        events=events,
        authorizations=authorizations,
        asserts_panics=asserts_panics,
        math_ops=math_ops,
        rounding_sites=rounding_sites,
        external_calls=external_calls,
        param_flow=dict(
            first_effect_pc=first_effect_pc,
            first_auth_pc=first_auth_pc,
            params=param_summary,
        ),
    )


class _LinearExtractor(Extractor):
    """Bounded linear-time CFG block-level summarizer when path count exceeds MAX_PATHS."""

    def __init__(self, program):
        super().__init__(program)
        self._expanded_helpers = set()
        self._stateful_helpers = set()
        self._timed_out = False
        self._lin_deadline = time.monotonic() + 10.0
        self._acc_epc, self._seen_epc = [], set()
        self._acc_eff, self._seen_eff = [], set()
        self._acc_asserts, self._seen_a = [], set()
        self._acc_math, self._seen_m = [], set()
        self._acc_conds, self._seen_c = [], set()

    def _harvest(self, s):
        for epc in s.effect_pcs:
            ce = _close(epc, s)
            fp = fingerprint(ce)
            if fp not in self._seen_epc:
                self._seen_epc.add(fp)
                self._acc_epc.append(ce)
        s.effect_pcs.clear()
        for ef in s.effects:
            ce = _close(ef, s)
            fp = fingerprint(ce)
            if fp not in self._seen_eff:
                self._seen_eff.add(fp)
                self._acc_eff.append(ce)
        s.effects.clear()
        for a in s.asserts:
            ca = _close(a, s)
            fp = fingerprint(ca)
            if fp not in self._seen_a:
                self._seen_a.add(fp)
                self._acc_asserts.append(ca)
        s.asserts.clear()
        for m in s.math_ops:
            cm = _close(m, s)
            fp = fingerprint(cm)
            if fp not in self._seen_m:
                self._seen_m.add(fp)
                self._acc_math.append(cm)
        s.math_ops.clear()
        if llbc_paths.classify_outcome(s) != "panic":
            for c in s.condition_pcs:
                cc = _close(c, s)
                fp = fingerprint(cc)
                if fp not in self._seen_c:
                    self._seen_c.add(fp)
                    self._acc_conds.append(cc)
        s.condition_pcs.clear()
        if len(s.conditions) > 32:
            s.conditions = s.conditions[-32:]

    def _merge_states(self, states):
        for s in states:
            self._harvest(s)
        if len(states) <= 1:
            return states
        falling = [s for s in states if s.outcome is None]
        exits = [s for s in states if s.outcome is not None]

        def _collapse(group):
            base = group[0].fork()
            base.cells = max(s.cells for s in group)
            base.pc = max(s.pc for s in group)
            changed = set(base.modified_cells)
            for other in group[1:]:
                changed.update(other.modified_cells)
            base.modified_cells = changed
            for cell in changed:
                first_fp = _freeze(_close(group[0].memory.get(cell), group[0]))
                if any(_freeze(_close(other.memory.get(cell), other)) != first_fp for other in group[1:]):
                    base.memory[cell] = {"opaque": "ite_merged"}
            return base

        out = []
        if falling:
            out.append(_collapse(falling))
        if exits:
            ret_exits = [s for s in exits if s.outcome == "return"]
            other_exits = [s for s in exits if s.outcome != "return"]
            if ret_exits:
                out.append(_collapse(ret_exits))
            if other_exits:
                out.append(_collapse(other_exits))
        return out

    def _block(self, block, frame, states, depth, stack):
        for statement in block["statements"]:
            if time.monotonic() > self._lin_deadline:
                self._timed_out = True
                return states[:1]
            running = [s for s in states if s.outcome is None]
            if not running:
                break
            out = [s for s in states if s.outcome is not None]
            for state in running:
                for res in self._statement(statement, frame, state, depth, stack):
                    if res.outcome == "panic":
                        self._panics += 1
                        for ap in res.asserts:
                            ca = _close(ap, res)
                            fp = fingerprint(ca)
                            if fp not in self._seen_a:
                                self._seen_a.add(fp)
                                self._acc_asserts.append(ca)
                    else:
                        out.append(res)
            states = self._merge_states(out)
        return states

    def _switch(self, switch, frame, state, depth, stack):
        self._harvest(state)
        data, blocks = switch["data"], switch["branches"]
        scrutinee = data["scrutinee"]
        cur_span = getattr(state, "_cur_span", None)
        is_disc = "Discriminant" in scrutinee
        if is_disc:
            term = self._deref(self._read(scrutinee["Discriminant"], frame, state), state)
            subject = {"discriminant": term}
        else:
            operand = scrutinee.get("Value", scrutinee) if isinstance(scrutinee, dict) else scrutinee
            term = self._deref(self._operand(operand, frame, state), state)
            subject = term
        cases = [(self._case(v), idx) for v, idx in data["branches"]]
        if is_disc and isinstance(term, dict) and "try_branch" in term:
            out = []
            for idx, branch, cf_term in llbc_paths._try_switch_arms(term, cases, state):
                for new_c in branch.conditions[len(branch.condition_pcs):]:
                    branch.condition_pcs.append({"pc": state.pc, "span": cur_span, "cond": new_c})
                if cf_term is not None:
                    self._write(scrutinee["Discriminant"], cf_term, frame, branch)
                out.extend(self._block(blocks[idx], frame, [branch], depth, stack))
            return self._merge_states(out)
        if is_disc and isinstance(term, dict) and (
            ("external_result" in term and term.get("fallible")) or "external_ok" in term
        ):
            out = []
            arms = [(c, i) for c, i in cases]
            if data.get("fallback") is not None:
                arms.append((None, data["fallback"]))
            for case, idx in arms:
                branch = state.fork() if len(arms) > 1 else state
                if case in ("Ok", 0):
                    branch.add_condition({"term": subject, "equals": "Ok"}, pc=state.pc, span=cur_span)
                    if "external_result" in term:
                        self._write(scrutinee["Discriminant"], {"external_ok": term["external_result"]}, frame, branch)
                    else:
                        self._write(scrutinee["Discriminant"], {"unwrap": term, "kind": "try_invoke_inner", "external_id": term["external_ok"]}, frame, branch)
                elif case in ("Err", 1) or case is None:
                    branch.add_condition({"term": subject, "equals": "Err"}, pc=state.pc, span=cur_span)
                    eid = term.get("external_result", term.get("external_ok"))
                    self._write(scrutinee["Discriminant"], {"external_err": eid}, frame, branch)
                out.extend(self._block(blocks[idx], frame, [branch], depth, stack))
            return self._merge_states(out)
        arms = [(c, i) for c, i in cases]
        if data.get("fallback") is not None:
            arms.append((None, data["fallback"]))
        out = []
        taken = [c for c, _ in cases]
        for case, index in arms:
            branch = state.fork() if len(arms) > 1 else state
            if case is None:
                branch.add_condition({"term": subject, "not_in": taken}, pc=state.pc, span=cur_span)
            else:
                branch.add_condition({"term": subject, "equals": case}, pc=state.pc, span=cur_span)
            out.extend(self._block(blocks[index], frame, [branch], depth, stack))
        return self._merge_states(out)

    def _call_function(self, fid, args, state, depth, stack):
        body = self.p.body(fid)
        frame = _Frame(fid, {})
        frame.locals[0] = state.alloc()
        for k, arg in enumerate(args, 1):
            frame.locals[k] = state.alloc(arg)
        states = self._block(body["body"], frame, [state], depth, stack)
        for s in states:
            if s.outcome in ("return", None):
                s.outcome = "return"
                s.ret = s.memory.get(frame.locals[0])
            self._harvest(s)
        return states[:1] if len(states) > 1 else states

    def _call(self, call, dest, frame, state, depth, stack):
        fid = self.p.callee(call["func"])
        if fid is not None and self.p.local(fid) and self.p.body(fid) is not None and fid in self._expanded_helpers and depth > 0:
            args = [self._operand(a, frame, state) for a in call["args"]]
            values = [self._deref(a, state) for a in args]
            helper_name = self.p.paths.get(fid, f"fn_{fid}")
            if fid in self._stateful_helpers:
                state.add_effect({
                    "effect": "opaque",
                    "reason": f"skipped_helper:{helper_name}",
                    "may_write": True,
                })
            self._write(dest, {"call": helper_name, "args": values}, frame, state)
            return [state]
        if fid is not None and self.p.local(fid) and self.p.body(fid) is not None:
            self._expanded_helpers.add(fid)
            acc_before = len(self._acc_eff)
            out_states = super()._call(call, dest, frame, state, depth, stack)
            if any(
                llbc_paths._effect_may_write(e)
                for e in list(self._acc_eff[acc_before:]) + [ef for s in out_states for ef in s.effects]
            ):
                self._stateful_helpers.add(fid)
            return out_states
        return super()._call(call, dest, frame, state, depth, stack)


def _cfg_summarize_endpoint(program, fid, params, panics=0, panic_asserts=()):
    """Produce a sound linear CFG summary when full path enumeration hits MAX_PATHS."""
    lin = _LinearExtractor(program)
    lin._panics = panics
    for ap in panic_asserts:
        fp = fingerprint(ap)
        if fp not in lin._seen_a:
            lin._seen_a.add(fp)
            lin._acc_asserts.append(ap)
    state = _State()
    args = [{"arg": name} for name in params]
    try:
        states = lin._call_function(fid, args, state, 0, [fid])
    except Unsupported as error:
        return dict(root=dict(def_id=fid, llbc_path=program.paths.get(fid)), params=params,
                    status="unsupported", issues=[str(error)], paths=None)
    if lin._timed_out:
        return dict(root=dict(def_id=fid, llbc_path=program.paths.get(fid)), params=params,
                    status="unsupported", issues=["linear cfg summary deadline exceeded"], paths=None)
    for s in states:
        lin._harvest(s)
    sum_state = _State()
    sum_state.outcome = "return"
    sum_state.effect_pcs = lin._acc_epc
    sum_state.effects = lin._acc_eff
    sum_state.asserts = lin._acc_asserts
    sum_state.math_ops = lin._acc_math
    sum_state.condition_pcs = lin._acc_conds
    summary_effects = list(lin._acc_eff)
    issues = sorted({e["reason"] for e in summary_effects if e.get("effect") == "opaque"})
    summary_path = dict(
        index=0,
        conditions=[],
        effects=summary_effects,
        result=_opaque("path_summarized"),
        outcome="ok",
        path_summarized=True,
    )
    v2 = _build_v2_summary(program, fid, params, [sum_state])
    res = dict(
        root=dict(def_id=fid, llbc_path=program.paths.get(fid)),
        params=params,
        status="extracted",
        path_summarized=True,
        issues=issues,
        panicking_paths=lin._panics,
        paths=[summary_path],
        **v2,
    )
    members = program.record_members()
    if members:
        res["record_members"] = members
    return res


def endpoint(program, fid):
    """The IR for one endpoint root function."""
    if program.body(fid) is None:
        return dict(root=dict(def_id=fid, llbc_path=program.paths.get(fid)), params=[],
                    status="unavailable", issues=["missing function body"], paths=None)
    extractor = Extractor(program)
    params = _params(program, fid)
    state = _State()
    args = [{"arg": name} for name in params]
    try:
        states = extractor._call_function(fid, args, state, 0, [fid])
    except Unsupported as error:
        if "too many paths" in str(error):
            return _cfg_summarize_endpoint(
                program, fid, params,
                panics=extractor._panics, panic_asserts=extractor._panic_asserts,
            )
        return dict(root=dict(def_id=fid, llbc_path=program.paths.get(fid)), params=params,
                    status="unsupported", issues=[str(error)], paths=None)
    paths, panics = [], extractor._panics
    for s in states:
        outcome = llbc_paths.classify_outcome(s)
        if outcome == "panic":
            panics += 1
            for ap in s.asserts:
                extractor._panic_asserts.append(_close(ap, s))
            continue
        effects = [_close(e, s) for e in s.effects]
        paths.append(dict(conditions=[_close(c, s) for c in s.conditions], effects=effects,
                          result=_close(s.ret, s), outcome=outcome))
    if len(paths) > MAX_PATHS:
        return _cfg_summarize_endpoint(
            program, fid, params,
            panics=panics, panic_asserts=extractor._panic_asserts,
        )
    issues = sorted({e["reason"] for p in paths for e in p["effects"] if e.get("effect") == "opaque"})
    for k, p in enumerate(paths):
        p["index"] = k
    v2 = _build_v2_summary(program, fid, params, states, extra_asserts=extractor._panic_asserts)
    res = dict(root=dict(def_id=fid, llbc_path=program.paths.get(fid)), params=params, status="extracted",
               issues=issues, panicking_paths=panics, paths=paths,
               **v2)
    members = program.record_members()
    if members:
        res["record_members"] = members
    return res


def extract_llbc(data, roots):
    """{name: Endpoint} for root function ids {name: def_id} of one LLBC document."""
    program = _Program(data)
    return {name: endpoint(program, fid) for name, fid in roots.items()}


def _candidate_llbc_paths(project, ep):
    """Return ordered sub-extraction contract.llbc paths for endpoints missing bodies in base LLBC."""
    seen = set()
    cands = []

    def _add(p):
        if p is None:
            return
        rp = Path(p).resolve()
        s = str(rp)
        if s not in seen and rp.is_file() and rp.parent.name != "shim":
            seen.add(s)
            cands.append(rp)

    for ev in (ep.get("evidence") or []) + (ep.get("files") or []):
        if isinstance(ev, dict) and ev.get("artifact"):
            art = Path(ev["artifact"])
            _add(art.parent.parent / "contract.llbc")

    pkg_dir = None
    wasm_path = (project.get("wasm") or {}).get("path")
    if isinstance(wasm_path, str):
        pkg_dir = Path(wasm_path).resolve().parent
    if pkg_dir is not None and pkg_dir.is_dir():
        _add(pkg_dir / "dependency-endpoints" / "contract.llbc")
        for pat in ("endpoint-*", "body-*", "keys-*", "keys-dispatch-*", "codec-*", "eta-*", "eta-keys-*", "keys-eta-*"):
            for cp in sorted(pkg_dir.glob(f"{pat}/contract.llbc")):
                _add(cp)
    for att in project.get("attempts") or []:
        if att.get("mode") != "native":
            continue
        argv = (att.get("flags") or {}).get("charon") or []
        if "--dest-file" in argv:
            idx = argv.index("--dest-file")
            if idx + 1 < len(argv):
                _add(argv[idx + 1])
    return cands


def _resolve_root_fid(cand_inv, cand_prog, ep, base_root_path=None):
    """Locate the endpoint root fid with an available body inside a sub-extraction LLBC."""
    from .scan import scan_dispatchers, scan_dispatched_roots
    rows = list(cand_inv.functions.values())
    dispatchers = scan_dispatchers(ep["name"], rows)
    if len(dispatchers) == 1:
        disp = dispatchers[0]
        roots = scan_dispatched_roots(
            ep["name"], [cand_inv.node(disp["id"]) if r["id"] == disp["id"] else r for r in rows]
        )
        if len(roots) == 1 and cand_prog.body(roots[0]["id"]) is not None:
            return roots[0]["id"]
    target_paths = []
    if base_root_path:
        target_paths.append(base_root_path)
    for ev in ep.get("evidence") or []:
        if isinstance(ev, dict) and isinstance(ev.get("rust"), str):
            target_paths.append(ev["rust"])
    for tp in target_paths:
        for fid, fpath in cand_prog.paths.items():
            if fpath == tp and cand_prog.body(fid) is not None:
                return fid
    suffix = "::" + ep["name"]
    for fid, fpath in cand_prog.paths.items():
        if fpath.endswith(suffix) and "::__" not in fpath and cand_prog.body(fid) is not None:
            return fid
    return None


def extract(scan):
    """IR for every scanned endpoint whose native LLBC and sub-extraction LLBC bodies resolve."""
    from . import helper_graph
    from .scan import scan_dispatchers, scan_dispatched_roots
    from .execution import CheckError, digest, require
    out = {}
    cand_cache = {}
    for package, project in scan["packages"].items():
        try:
            inventory, pin = helper_graph._load(project, ("native", "native-compatible"))
        except (CheckError, OSError) as error:
            for ep in project.get("endpoints", []):
                out[f"{package}::{ep['name']}"] = dict(status="unavailable", issues=[str(error)], paths=None)
            continue
        program = _Program(inventory.data)
        rows = list(inventory.functions.values())
        for ep in project.get("endpoints", []):
            key = f"{package}::{ep['name']}"
            base_root_path = None
            try:
                dispatchers = scan_dispatchers(ep["name"], rows)
                require(len(dispatchers) == 1, "missing or ambiguous dispatcher")
                dispatcher = dispatchers[0]
                roots = scan_dispatched_roots(
                    ep["name"], [inventory.node(dispatcher["id"]) if r["id"] == dispatcher["id"] else r for r in rows])
                require(len(roots) == 1, "missing or ambiguous dispatcher target")
                base_root_path = roots[0].get("path")
                row = endpoint(program, roots[0]["id"])
            except CheckError as error:
                row = dict(status="unavailable", issues=[f"root: {error}"], paths=None)
            if row.get("status") == "unavailable":
                for cand_path in _candidate_llbc_paths(project, ep):
                    c_key = str(cand_path)
                    if c_key not in cand_cache:
                        try:
                            diverging_calls.recorded(cand_path)
                            payload = json.loads(cand_path.read_text(encoding="utf-8"))
                            require(isinstance(payload, dict) and isinstance(payload.get("translated"), dict),
                                    "malformed LLBC payload")
                            raw = payload["translated"]
                            cand_inv = helper_graph._Inventory(raw)
                            cand_cache[c_key] = (cand_inv, _Program(cand_inv.data), digest(cand_path))
                        except (CheckError, OSError, ValueError, json.JSONDecodeError):
                            cand_cache[c_key] = None
                    loaded = cand_cache[c_key]
                    if loaded is None:
                        continue
                    cand_inv, cand_prog, cand_pin = loaded
                    cand_fid = _resolve_root_fid(cand_inv, cand_prog, ep, base_root_path=base_root_path)
                    if cand_fid is None:
                        continue
                    cand_row = endpoint(cand_prog, cand_fid)
                    if cand_row.get("status") != "unavailable":
                        row = cand_row
                        pin_used = cand_pin
                        row["llbc_source"] = c_key
                        break
                else:
                    pin_used = pin
            else:
                pin_used = pin
            row["llbc_sha256"] = pin_used
            out[key] = row
    return dict(format=FORMAT, endpoints=out, sha256=fingerprint(out))


# ---------------------------------------------------------------------------
# Aeneas Funs.lean name lookup (SPEC §6).

_RUST_FUN_ATTR = re.compile(r'@\[rust_fun\s+"([^"]+)"\]')
_DOCSTRING_PATH = re.compile(r'/--\s*\[([^\]]+)\]:')
_LEAN_DEF = re.compile(r'^(?:def|axiom)\s+([^\s:(]+)')


def funs_names(funs_lean_path):
    """Map {llbc_path: funs_name} from an Aeneas Funs.lean or FunsExternal.lean file."""
    path = Path(funs_lean_path)
    if not path.is_file():
        return {}
    mapping, pending = {}, None
    lines = path.read_text().splitlines()
    for i, line in enumerate(lines):
        m = _RUST_FUN_ATTR.search(line)
        if not m and line.strip() == "@[rust_fun" and i + 1 < len(lines):
            m = re.search(r'"([^"]+)"\]', lines[i + 1])
        if m:
            pending = m.group(1)
            continue
        dm = _DOCSTRING_PATH.search(line)
        if dm and pending is None:
            pending = dm.group(1)
            continue
        lm = _LEAN_DEF.match(line.strip())
        if lm and pending is not None:
            mapping[pending] = lm.group(1)
            pending = None
    return mapping


# ---------------------------------------------------------------------------
# Adapter to effect_records (SPEC §4).

_OP_SYM = {"add": "+", "sub": "-", "mul": "*", "div": "/"}


def _term_str(term, reads=None):
    reads = reads or {}
    if not isinstance(term, dict):
        return str(term)
    if "arg" in term:
        return term["arg"] if isinstance(term["arg"], str) else _term_str(term["arg"], reads)
    if "loop_item" in term:
        return term["loop_item"] if isinstance(term["loop_item"], str) else str(term["loop_item"])
    if "current_contract" in term:
        return effect_records.POOL
    if "const" in term:
        val, ty = term["const"], (term.get("ty") or "").lower()
        if isinstance(val, bool):
            return "true" if val else "false"
        return f"{val}{ty}" if ty in ("i32", "i64", "i128", "u32", "u64", "u128") else str(val)
    if "read" in term:
        return reads.get(term["read"], f"r{term['read']}")
    if "token_result" in term:
        return f"t{term['token_result']}"
    if "external_result" in term:
        return f"ext{term['external_result']}"
    if "token_client" in term:
        return _term_str(term["token_client"], reads)
    if "unwrap" in term:
        inner_term = term["unwrap"]
        kind = term.get("kind", "unwrap")
        if isinstance(inner_term, dict) and "loop_item" in inner_term:
            return inner_term["loop_item"]
        if kind in ("unwrap", "expect", "unwrap_or_else") and isinstance(inner_term, dict) and "read" in inner_term:
            return _term_str(inner_term, reads)
        inner = _term_str(inner_term, reads)
        if kind == "unwrap_or" and "default" in term:
            return f"{inner}.unwrap_or({_term_str(term['default'], reads)})"
        if kind == "unwrap_or_else":
            return f"{inner}.unwrap()"
        return f"{inner}.{kind}()"
    if "op" in term and "args" in term:
        op, args = term["op"], term["args"]
        if len(args) == 2:
            a, b = _term_str(args[0], reads), _term_str(args[1], reads)
            if term.get("overflow") == "checked" and op in ("add", "sub"):
                return f"{a}.checked_{op}({b}).unwrap()"
            if op in _OP_SYM:
                return f"({a}{_OP_SYM[op]}{b})"
        return f"{op}({', '.join(_term_str(a, reads) for a in args)})"
    if "map_get" in term:
        return f"{_term_str(term['map_get'], reads)}.get({_term_str(term['key'], reads)})"
    if "field" in term and "of" in term:
        if term["field"] == "0" and isinstance(term["of"], dict) and "loop_item" in term["of"]:
            return term["of"]["loop_item"]
        return f"{_term_str(term['of'], reads)}.{term['field']}"
    if "ctor" in term:
        variant = term.get("variant") or term["ctor"]
        fields = term.get("fields") or {}
        if not fields:
            return variant
        return f"{variant}({', '.join(_term_str(v, reads) for v in fields.values())})"
    if "call" in term:
        callee, cargs = term["call"], term.get("args", [])
        if len(cargs) == 2 and (callee.endswith("::checked_add") or callee.endswith("::checked_sub")):
            op_name = "checked_add" if callee.endswith("::checked_add") else "checked_sub"
            return f"{_term_str(cargs[0], reads)}.{op_name}({_term_str(cargs[1], reads)})"
        return f"{callee}({', '.join(_term_str(a, reads) for a in cargs)})"
    if "opaque" in term:
        return f"opaque({term['opaque']})"
    return json.dumps(term, sort_keys=True)


def _key_parts(key):
    """(field_name, address_str_or_None) for a storage key term."""
    if isinstance(key, dict) and "ctor" in key:
        field = key.get("variant") or key["ctor"].rsplit("::", 1)[-1]
        fields = key.get("fields") or {}
        if len(fields) == 1:
            val = next(iter(fields.values()))
            return field, _term_str(val)
        return field, None
    return _term_str(key), None


def _unwrap_read(cur):
    while isinstance(cur, dict) and "unwrap" in cur and cur.get("kind") in ("unwrap", "expect", "unwrap_or_else"):
        cur = cur["unwrap"]
    return cur["read"] if isinstance(cur, dict) and "read" in cur else None


def _unwind_map_sets(value):
    """If value is a chain of map_set over a read, return (base_read_id, [(key, val), ...])."""
    updates = []
    cur = value
    while isinstance(cur, dict) and "map_set" in cur:
        updates.append((cur["key"], cur["value"]))
        cur = cur["map_set"]
    base_id = _unwrap_read(cur) if updates else None
    if base_id is not None:
        updates.reverse()
        return base_id, updates
    return None, []


def _unwrap_ctor_field(term):
    if isinstance(term, dict) and "call" in term and term["call"].endswith("::raw") and len(term.get("args", [])) == 1:
        term = term["args"][0]
    if isinstance(term, dict) and "field" in term and "of" in term:
        return term["field"], _unwrap_read(term["of"])
    return None, None


def _unwind_with_sets(value):
    """If value is a chain of struct field updates or a Ctor over a read struct, return (base_read_id, [(field, val), ...])."""
    updates = []
    cur = value
    while isinstance(cur, dict) and "with" in cur:
        updates.append((cur["field"], cur["value"]))
        cur = cur["with"]
    base_id = _unwrap_read(cur) if updates else None
    if base_id is not None:
        updates.reverse()
        return base_id, updates
    if isinstance(value, dict) and "ctor" in value and isinstance(value.get("fields"), dict):
        base_ids = set()
        for fname, fval in value["fields"].items():
            cf, cid = _unwrap_ctor_field(fval)
            if cf == fname and cid is not None:
                base_ids.add(cid)
        if len(base_ids) == 1:
            bid = next(iter(base_ids))
            c_updates = []
            for fname, fval in value["fields"].items():
                cf, cid = _unwrap_ctor_field(fval)
                if cf == fname and cid == bid:
                    continue
                c_updates.append((fname, fval))
            if c_updates:
                return bid, c_updates
    return None, []


def _map_set_depth(term):
    """Count how many map_set updates wrap the underlying read in a map term."""
    depth = 0
    while isinstance(term, dict) and "map_set" in term:
        depth += 1
        term = term["map_set"]
    return depth


def _subst_entry(term, entry_var):
    """Replace map_get / unwrap(map_get) entry base in a FieldSet RHS with entry_var."""
    if not isinstance(term, dict):
        return term
    if "unwrap" in term and isinstance(term["unwrap"], dict) and "map_get" in term["unwrap"]:
        return {"arg": entry_var}
    if "map_get" in term:
        return {"arg": entry_var}
    if "field" in term and "of" in term:
        return dict(term, of=_subst_entry(term["of"], entry_var))
    if "args" in term and isinstance(term["args"], list):
        return dict(term, args=[_subst_entry(a, entry_var) for a in term["args"]])
    if "unwrap" in term:
        return dict(term, unwrap=_subst_entry(term["unwrap"], entry_var))
    return term


def _entry_read_expr(base_term, map_var, reads, max_depth):
    """(depth, let_value_str) for a Map<Address, Struct> entry read."""
    if isinstance(base_term, dict) and "unwrap" in base_term and isinstance(base_term["unwrap"], dict) and "map_get" in base_term["unwrap"]:
        mg = base_term["unwrap"]
        depth = min(_map_set_depth(mg["map_get"]), max_depth)
        return depth, f"{map_var}.get({_term_str(mg['key'], reads)}).unwrap()"
    if isinstance(base_term, dict) and "map_get" in base_term:
        depth = min(_map_set_depth(base_term["map_get"]), max_depth)
        return depth, f"{map_var}.get({_term_str(base_term['key'], reads)}).unwrap()"
    base_str = _term_str(base_term, reads)
    val = base_str if base_str.endswith((".unwrap()", ".unwrap_optimized()")) else f"{base_str}.unwrap()"
    return max_depth, val


def _lift_map_reads(term, reads, by_depth, seq, map_var, max_depth):
    """Bind map_get / unwrap_or(map_get, d) subterms to Let records bucketed by map_set depth."""
    if not isinstance(term, dict):
        return term, seq
    if "unwrap" in term and isinstance(term["unwrap"], dict) and "map_get" in term["unwrap"]:
        mg = term["unwrap"]
        depth = min(_map_set_depth(mg["map_get"]), max_depth)
        var = f"v{seq}"
        seq += 1
        k_str = _term_str(mg["key"], reads)
        kind = term.get("kind", "unwrap")
        if kind == "unwrap_or" and "default" in term:
            val = f"{map_var}.get({k_str}).unwrap_or({_term_str(term['default'], reads)})"
        else:
            val = f"{map_var}.get({k_str}).{kind}()"
        by_depth.setdefault(depth, []).append(effect_records.Let(bind=var, value=val))
        return {"arg": var}, seq
    if "map_get" in term:
        depth = min(_map_set_depth(term["map_get"]), max_depth)
        var = f"v{seq}"
        seq += 1
        val = f"{map_var}.get({_term_str(term['key'], reads)})"
        by_depth.setdefault(depth, []).append(effect_records.Let(bind=var, value=val))
        return {"arg": var}, seq
    if "args" in term and isinstance(term["args"], list):
        new_args = []
        for a in term["args"]:
            na, seq = _lift_map_reads(a, reads, by_depth, seq, map_var, max_depth)
            new_args.append(na)
        return dict(term, args=new_args), seq
    return term, seq


def _lift_field_rhs(term, reads, out, seq):
    """Lift non-leaf RHS of struct FieldSet (e.g. amount/100 or nested checked_sub) into Opaque(value)."""
    if not isinstance(term, dict):
        return term, seq
    if "op" in term and "args" in term and len(term["args"]) == 2:
        a, b = term["args"]
        if isinstance(a, dict) and ("field" in a or "read" in a or "unwrap" in a):
            if isinstance(b, dict) and ("op" in b or "call" in b or "unwrap" in b):
                var = f"v{seq}"
                seq += 1
                out.append(effect_records.Opaque(kind="value", text=_term_str(b, reads), bind=var))
                return dict(term, args=[a, {"arg": var}]), seq
    inner = term.get("unwrap") if isinstance(term.get("unwrap"), dict) else term
    call_name = inner.get("call", "")
    if call_name.endswith(("::checked_add", "::checked_sub")) and len(inner.get("args", [])) == 2:
        a, b = inner["args"]
        if isinstance(a, dict) and ("field" in a or "read" in a or "unwrap" in a):
            if isinstance(b, dict) and ("op" in b or "call" in b or "unwrap" in b):
                var = f"v{seq}"
                seq += 1
                out.append(effect_records.Opaque(kind="value", text=_term_str(b, reads), bind=var))
                new_inner = dict(inner, args=[a, {"arg": var}])
                return (dict(term, unwrap=new_inner) if "unwrap" in term else new_inner), seq
    return term, seq


_CMP_SYM = {"gt": ">", "ge": ">=", "lt": "<", "le": "<=", "eq": "==", "ne": "!="}
_CMP_INV = {">": "<=", ">=": "<", "<": ">=", "<=": ">", "==": "!=", "!=": "=="}


def _guard_text(cond, reads, lifted_terms=None):
    """Render a boolean comparison path condition as `assert!(lhs op rhs)` for guard encoding."""
    if not isinstance(cond, dict):
        return None
    if "equals" in cond:
        eq = cond.get("equals")
    elif isinstance(cond.get("not_in"), list) and len(cond["not_in"]) == 1:
        excluded = cond["not_in"][0]
        if excluded not in (0, 1, False, True):
            return None
        eq = 1 if excluded in (0, False) else 0
    else:
        return None
    term = cond.get("term")
    if eq not in (0, 1, False, True) or not isinstance(term, dict):
        return None
    if term.get("op") == "not" and len(term.get("args") or []) == 1:
        term = term["args"][0]
        eq = 0 if eq in (1, True) else 1
    if not isinstance(term, dict) or term.get("op") not in _CMP_SYM or len(term.get("args") or []) != 2:
        return None
    sym = _CMP_SYM[term["op"]]
    if eq in (0, False):
        sym = _CMP_INV[sym]
    a, b = term["args"]
    lifted = lifted_terms or {}
    a_str = lifted.get(_term_str(a, reads), _term_str(a, reads))
    b_str = lifted.get(_term_str(b, reads), _term_str(b, reads))
    return f"assert!({a_str}{sym}{b_str})"


def to_records(endpoint_row, path):
    """Convert one IR Path into a list of typed effect_records (SPEC §4)."""
    if not isinstance(path, dict):
        return []
    out, reads, entry_seq = [], {}, 0
    raw_effects = path.get("effects") if isinstance(path, dict) else None
    for eff in (raw_effects if isinstance(raw_effects, list) else []):
        if not isinstance(eff, dict):
            continue
        kind = eff.get("effect")
        if kind == "read":
            field, addr = _key_parts(eff["key"])
            eid = eff.get("id", len(reads))
            bind = f"r{eid}"
            reads[eid] = bind
            cls = effect_records.Get if eff["op"] == "get" else effect_records.Has
            out.append(cls(field=field, address=addr, bind=bind))
        elif kind == "write":
            field, addr = _key_parts(eff["key"])
            if eff["op"] == "remove":
                out.append(effect_records.Remove(field=field, address=addr))
            else:
                base_id, updates = _unwind_map_sets(eff.get("value"))
                if base_id is not None:
                    map_var = reads.get(base_id, f"r{base_id}")
                    by_depth, staged = {}, []
                    for k_term, v_term in updates:
                        k_str = _term_str(k_term, reads)
                        if isinstance(v_term, dict) and "with" in v_term:
                            entry_var = f"entry{entry_seq}"
                            entry_seq += 1
                            depth, let_val = _entry_read_expr(v_term["with"], map_var, reads, len(updates))
                            pre_recs = []
                            lifted_rhs, entry_seq = _lift_field_rhs(v_term["value"], reads, pre_recs, entry_seq)
                            fval_str = _term_str(_subst_entry(lifted_rhs, entry_var), reads)
                            if fval_str.startswith("(") and fval_str.endswith(")"):
                                fval_str = fval_str[1:-1]
                            if depth < len(staged):
                                by_depth.setdefault(depth, []).append(
                                    effect_records.Let(bind=entry_var, value=let_val))
                                staged.append((
                                    *pre_recs,
                                    effect_records.FieldSet(
                                        variable=entry_var, member=v_term["field"], value=fval_str),
                                    effect_records.MapSet(variable=map_var, index=k_str, value=entry_var),
                                ))
                            else:
                                staged.append((
                                    effect_records.Let(bind=entry_var, value=let_val),
                                    *pre_recs,
                                    effect_records.FieldSet(
                                        variable=entry_var, member=v_term["field"], value=fval_str),
                                    effect_records.MapSet(variable=map_var, index=k_str, value=entry_var),
                                ))
                        else:
                            lifted, entry_seq = _lift_map_reads(
                                v_term, reads, by_depth, entry_seq, map_var, len(updates))
                            staged.append((
                                effect_records.MapSet(
                                    variable=map_var, index=k_str, value=_term_str(lifted, reads)),
                            ))
                    for step_idx, recs_tuple in enumerate(staged):
                        out.extend(by_depth.get(step_idx, ()))
                        out.extend(recs_tuple)
                    out.extend(by_depth.get(len(staged), ()))
                    out.append(effect_records.Set(field=field, address=addr, value=map_var))
                else:
                    struct_id, f_updates = _unwind_with_sets(eff.get("value"))
                    if struct_id is not None:
                        struct_var = reads.get(struct_id, f"r{struct_id}")
                        for f_name, f_val in f_updates:
                            lifted_val, entry_seq = _lift_field_rhs(f_val, reads, out, entry_seq)
                            out.append(effect_records.FieldSet(
                                variable=struct_var, member=f_name, value=_term_str(lifted_val, reads)))
                        out.append(effect_records.Set(field=field, address=addr, value=struct_var))
                    else:
                        out.append(effect_records.Set(
                            field=field, address=addr, value=_term_str(eff.get("value"), reads)))
        elif kind == "token":
            method = eff["method"]
            args = eff.get("args", [])
            arg_strs = [_term_str(a, reads) for a in args]
            expected = effect_records.TOKEN_METHODS.get(method)
            if expected is not None and len(arg_strs) == expected and not any("," in s for s in arg_strs):
                bind = f"t{eff.get('id', len(out))}" if method == "balance" else None
                out.append(effect_records.TokenCall(
                    token=_term_str(eff["token"], reads), method=method,
                    args=",".join(arg_strs), bind=bind))
            else:
                out.append(effect_records.Opaque(
                    kind="external_call",
                    text=f"{_term_str(eff['token'], reads)}.{method}({', '.join(arg_strs)})"))
        elif kind == "auth":
            out.append(effect_records.RequireAuth(address=_term_str(eff["address"], reads)))
        elif kind == "ttl":
            out.append(effect_records.Opaque(kind="ttl", text=f"{eff.get('durability', 'storage')}.extend_ttl"))
        elif kind == "event":
            out.append(effect_records.Opaque(kind="event", text="events.publish"))
        elif kind == "external_call":
            out.append(effect_records.Opaque(kind="external_call",
                                            text=f"invoke_contract({_term_str(eff.get('function'), reads)})"))
        elif kind == "opaque":
            out.append(effect_records.Opaque(kind="call", text=eff.get("reason", "opaque")))
        elif kind == "loop":
            summary = eff.get("summary")
            summary = summary if isinstance(summary, dict) else {}
            per_item = summary.get("per_item_paths") or []
            if len(per_item) == 1 and isinstance(per_item[0], dict):
                out.extend(to_records(endpoint_row, per_item[0]))
            else:
                out.append(effect_records.Opaque(kind="call", text=f"for_each({eff.get('loop_id', 'loop')})"))
    lifted_terms = {r.text: r.bind for r in out if isinstance(r, effect_records.Opaque) and r.kind == "value" and r.bind}
    guards = []
    for cond in (path.get("conditions") or []):
        if not isinstance(cond, dict):
            continue
        text = _guard_text(cond, reads, lifted_terms)
        if text is not None:
            guards.append(effect_records.Opaque(kind="guard", text=text))
    return out + guards


def _expand_loop_paths(path):
    """Expand any for_each loop summary with multiple per-item paths into flat paths."""
    raw_effects = path.get("effects") if isinstance(path, dict) else None
    if not isinstance(raw_effects, list):
        return [path]
    loops = [e for e in raw_effects if isinstance(e, dict) and e.get("effect") == "loop"
             and isinstance((e.get("summary") or {}).get("per_item_paths"), list)
             and len((e.get("summary") or {}).get("per_item_paths") or []) > 1]
    if not loops:
        return [path]
    first = loops[0]
    out = []
    for sub in first["summary"]["per_item_paths"]:
        if not isinstance(sub, dict) or sub.get("outcome") == "err":
            continue
        merged_effs = []
        sub_effs = sub.get("effects") if isinstance(sub.get("effects"), list) else []
        for e in raw_effects:
            if e is first:
                merged_effs.extend(sub_effs)
            else:
                merged_effs.append(e)
        sub_conds = sub.get("conditions") if isinstance(sub.get("conditions"), list) else []
        out.append(dict(path, conditions=list(path.get("conditions", [])) + list(sub_conds),
                        effects=merged_effs))
    return out


def records(endpoint_row):
    """Return [(path, [EffectRecord])] for all extracted paths of an endpoint."""
    out = []
    for path in (endpoint_row.get("paths") or []):
        for expanded in _expand_loop_paths(path):
            out.append((expanded, to_records(endpoint_row, expanded)))
    return out


# ---------------------------------------------------------------------------
# Draft analysis (SPEC §5).


def _key_expr(key, fallback):
    if isinstance(key, dict) and "ctor" in key and key.get("variant"):
        enum_name = key["ctor"].rsplit("::", 1)[-1]
        return f"{enum_name}::{key['variant']}" if enum_name else key["variant"]
    return fallback


def _endpoint_context(abi, ep, path, recs):
    """Build (method_row, fields) for one extracted IR path."""
    fields, local_types = {}, {}
    for p in ep.get("paths") or []:
        for expanded in _expand_loop_paths(p):
            for eff in expanded.get("effects", []):
                if eff.get("effect") in ("read", "write"):
                    f_name, _ = _key_parts(eff["key"])
                    ty = eff.get("ty") or "i128"
                    fields.setdefault(f_name, dict(storage=eff["durability"],
                                                   key=_key_expr(eff["key"], f_name), type=ty))
                    if eff.get("effect") == "read" and "id" in eff and eff.get("ty"):
                        local_types[f"r{eff['id']}"] = eff["ty"]
                elif eff.get("effect") == "loop":
                    for sub in (eff.get("summary") or {}).get("per_item_paths") or []:
                        for se in sub.get("effects", []):
                            if se.get("effect") in ("read", "write"):
                                f_name, _ = _key_parts(se["key"])
                                ty = se.get("ty") or "i128"
                                fields.setdefault(f_name, dict(storage=se["durability"],
                                                               key=_key_expr(se["key"], f_name), type=ty))
                                if se.get("effect") == "read" and "id" in se and se.get("ty"):
                                    local_types[f"r{se['id']}"] = se["ty"]
    for r in recs:
        if isinstance(r, effect_records.Opaque) and r.kind == "value" and r.bind:
            local_types.setdefault(r.bind, "i128")
    from . import state_candidates
    inputs = {arg["name"]: ("Address" if state_candidates._abi_type(arg["type"]) == "address"
                            else state_candidates._abi_type(arg["type"]))
              for arg in abi.get("inputs", [])}
    for node in _walk(ep.get("paths") or []):
        if isinstance(node, dict) and "loop_item" in node:
            inputs.setdefault(node["loop_item"], "Struct")
    row = dict(inputs=inputs, effects=[effect_records.to_dict(r) for r in recs],
               output=None, local_types=local_types,
               record_members=ep.get("record_members", {}), untyped_client_calls=0)
    return row, fields


def draft_context(ir, scan, row):
    """Build (method, fields, field) from pinned LLBC IR for map_drafts.drafts_for, or None."""
    from . import state_candidates
    target, = row["entrypoints"]
    ep = ir.get("endpoints", {}).get(target)
    if not ep or ep.get("status") != "extracted" or not ep.get("paths"):
        return None
    if fingerprint(ep) != row["dependencies"].get("effects_sha256"):
        return None
    inventory = state_candidates._inventory(scan)
    abi = inventory.get(target)
    if not abi:
        return None
    path_idx = row.get("path_index")
    path = next((p for p in ep["paths"] if p.get("index") == path_idx), ep["paths"][0])
    recs = to_records(ep, path)
    method, fields = _endpoint_context(abi, ep, path, recs)
    predicate = row["predicate"]
    field = next((f for f, v in fields.items()
                  if v["key"] == predicate["collection"]["field"]
                  and v["storage"] == predicate["collection"]["storage"]), None)
    return (method, fields, field) if field else None


def analyze(scan, resolutions, closures, selected=None, *, ir=None):
    """Run draft/goal inference over LLBC effects without modifying state_candidates.py."""
    from . import keyed_drafts, state_candidates
    if ir is None:
        ir = extract(scan)
    inventory = state_candidates._inventory(scan)
    targets = sorted(inventory if selected is None else set(selected))
    self_auth = {}
    for package, project in scan.get("packages", {}).items():
        wasm = (project.get("wasm") or {}).get("path")
        exports = None
        if isinstance(wasm, str):
            wpath = Path(wasm)
            exports = state_candidates.wasm_exports(
                wpath if wpath.is_absolute() else Path(scan["workspace"]) / wpath)
        self_auth[package] = exports is not None and "__check_auth" not in exports
    rows, coverage = [], {}
    for target in targets:
        abi = inventory[target]
        detail = dict(status="unsupported_effects", drafts=0, outputs=abi.get("outputs"))
        coverage[target] = detail
        ep = ir.get("endpoints", {}).get(target) or {}
        if ep.get("status") != "extracted" or not ep.get("paths"):
            detail["diagnostics"] = ep.get("issues") or [ep.get("status", "unavailable")]
            continue
        site = resolutions.get(target, {})
        excluded = self_auth.get(target.split("::")[0], False)
        seen_predicates = set()
        for path, recs in records(ep):
            if path.get("outcome") == "err":
                continue
            row, fields = _endpoint_context(abi, ep, path, recs)
            has_token = any(isinstance(r, effect_records.TokenCall) for r in recs)
            path_self_auth = excluded and has_token
            deps = dict(abi_sha256=fingerprint(abi), llbc_sha256=ep.get("llbc_sha256"),
                        effects_sha256=fingerprint(ep), source="llbc")
            if path_self_auth:
                deps["self_auth_exclusion"] = True
            goals = list(state_candidates._goals(row, fields, path_self_auth)) + list(keyed_drafts.goals(row, fields))
            for predicate, description in goals:
                pred_fp = fingerprint(predicate)
                dedup_fp = fingerprint([pred_fp, row["effects"]])
                if dedup_fp in seen_predicates:
                    continue
                seen_predicates.add(dedup_fp)
                key = fingerprint([target, path["index"], predicate["collection"], predicate["operation"]])
                item = dict(id=f"state-{predicate['operation']}-{key[:20]}", kind="accounting",
                            entrypoints=[target], predicate=predicate, description=description,
                            citation=f"{site.get('file', 'llbc')}#L{site.get('line', 0)}",
                            source="inferred", intent="inferred", locked=False, status="open",
                            proof="open", correspondence="open", dependencies=deps,
                            dependencies_sha256=fingerprint(deps),
                            assumptions=["Derived from pinned native Charon LLBC (srbl-llbc-effects-v1)."],
                            path_index=path["index"], path_conditions=path.get("conditions", []))
                item["sha256"] = fingerprint(item)
                rows.append(item)
                detail["status"] = "drafted"
                detail["drafts"] += 1
        if detail["drafts"] == 0:
            detail["status"] = "no_supported_update"
            if not any(e.get("effect") in ("read", "write")
                       for p in ep["paths"] for e in p.get("effects", [])):
                detail["diagnostics"] = [state_candidates.NO_STORAGE_EFFECTS]
    return rows, coverage


# ---------------------------------------------------------------------------
# Fields and the differential against the source-text reader.

def field(key):
    """(field name, key arguments) of a storage key term, named as the text reader names it:
    the key's enum variant with its first letter lowercased. None for a key it cannot name."""
    if isinstance(key, dict) and "ctor" in key and key.get("variant"):
        variant = key["variant"]
        return variant[0].lower() + variant[1:], list((key.get("fields") or {}).values())
    return None


def accesses(row):
    """{(op, field)} over every success path of one endpoint, or None when it was not extracted."""
    if not row or row.get("paths") is None:
        return None
    out = set()
    for path in row["paths"]:
        if path.get("outcome") == "err":
            continue
        for effect in path["effects"]:
            if effect.get("effect") in ("read", "write"):
                named = field(effect["key"])
                out.add((effect["op"], named[0] if named else "?"))
            elif effect.get("effect") == "loop":
                for sub in (effect.get("summary") or {}).get("per_item_paths") or []:
                    if sub.get("outcome") == "err":
                        continue
                    for se in sub.get("effects", []):
                        if se.get("effect") in ("read", "write"):
                            named = field(se["key"])
                            out.add((se["op"], named[0] if named else "?"))
    return out


def intent_context(ir, scan, target):
    """Build (analysis, method, fields) for `intent_settlement` from extracted LLBC IR, or None."""
    from . import state_candidates
    ep = (ir or {}).get("endpoints", {}).get(target)
    if not ep or ep.get("status") != "extracted" or not ep.get("paths"):
        return None
    inventory = state_candidates._inventory(scan)
    if target not in inventory:
        return None
    abi = inventory[target]
    name = target.split("::", 1)[1]
    for path, recs in records(ep):
        if path.get("outcome") == "err":
            continue
        method, fields = _endpoint_context(abi, ep, path, recs)
        return dict(status="supported", fields=fields, endpoints={name: method}), method, fields
    return None
