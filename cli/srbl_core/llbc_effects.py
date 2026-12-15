"""Endpoint effects derived from the pinned native Charon LLBC (SPEC: srbl-llbc-effects-v1).

The extractor symbolically executes each endpoint's LLBC body: local functions
and closures are inlined, SDK calls are recognized only by their exact
impl-qualified LLBC paths (`SDK`), and every branch forks a path. Values are
terms over endpoint parameters, constants and earlier storage reads. Anything
unrecognized becomes an Opaque term or effect with a reason; nothing is guessed.
"""
import copy
import json
import re
import time
from pathlib import Path

from . import effect_records, extraction, llbc_paths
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

FORMAT = "srbl-llbc-effects-v1"
MAX_PATHS = 32
MAX_STATES = 1024
MAX_DEPTH = 16
MAX_STEPS = 80_000
MAX_ENDPOINT_SECONDS = 2.0


def _freeze(x):
    if isinstance(x, dict):
        return tuple(sorted((k, _freeze(v)) for k, v in x.items()))
    if isinstance(x, (list, tuple)):
        return tuple(_freeze(v) for v in x)
    return x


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
               _STORAGE + "{soroban_sdk::storage::Instance}": "instance"}
_HANDLES = {_STORAGE + "{soroban_sdk::storage::Storage}::" + d: d for d in ("persistent", "temporary", "instance")}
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
           "std::panicking::", "core::panic")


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
        if not isinstance(ty, dict):
            return None
        if "Literal" in ty or "Scalar" in ty:
            lit = ty.get("Literal") if "Literal" in ty else ty.get("Scalar")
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
            if short == "Map":
                g = (adt.get("generics") or {}).get("types") or []
                if len(g) >= 2:
                    k, v = self.ty_str(g[0]), self.ty_str(g[1])
                    if k and v:
                        return f"Map<{k},{v}>"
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


class _Frame:
    def __init__(self, fid, locals_):
        self.fid = fid
        self.locals = locals_  # index -> cell


class Extractor:
    def __init__(self, program):
        self.p = program
        self.globals = {}
        self._panics = 0
        self._steps = 0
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
            return {"op": op.lower(), "args": [self._deref(self._operand(left, frame, state), state),
                                               self._deref(self._operand(right, frame, state), state)],
                    "overflow": (mode or "wrap").lower()}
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
            if self._steps > MAX_STEPS or ((self._steps & 63) == 0 and time.monotonic() > self._deadline):
                raise Unsupported("too many paths")
            out = [s for s in states if s.outcome is not None]
            for state in running:
                for res in self._statement(statement, frame, state, depth, stack):
                    if res.outcome == "panic":
                        self._panics += 1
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
            return llbc_paths.assert_states(kind["Assert"]["assert"], self, frame, state)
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
        cases = []
        for value, index in data["branches"]:
            cases.append((self._case(value), index))
        if is_disc and isinstance(term, dict) and "try_branch" in term:
            out = []
            for idx, branch, cf_term in llbc_paths._try_switch_arms(term, cases, state):
                if cf_term is not None:
                    self._write(scrutinee["Discriminant"], cf_term, frame, branch)
                out.extend(self._block(blocks[idx], frame, [branch], depth, stack))
            return out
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
            state.effects.append({"effect": "opaque", "reason": "unresolved call", "may_write": True})
            self._write(dest, _opaque("unresolved call"), frame, state)
            return [state]
        path = self.p.paths.get(fid, "")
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
            out = []
            for tag, branch, val in llbc_paths._unwrap_fork(unwrap_kind, arg, state):
                if tag == "ok":
                    if unwrap_kind == "unwrap_or" and len(derefed) > 1 and isinstance(val, dict) and "default" not in val:
                        val = dict(val, default=derefed[1])
                    self._write(dest, val, frame, branch)
                out.append(branch)
            return out
        sdk = self._sdk(path, args, state, depth, stack,
                        generics=((call["func"].get("Regular") or {}).get("generics") or {}).get("types") or ())
        if sdk is not None:
            kind, value = sdk
            if kind == "panic":
                state.outcome = "panic"
                return [state]
            self._write(dest, value, frame, state)
            return [state]
        if self.p.local(fid) and self.p.body(fid) is not None:
            if depth >= MAX_DEPTH or fid in stack:
                state.effects.append({"effect": "opaque", "reason": f"recursion or depth at {path}",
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
            state.effects.append({"effect": "opaque", "reason": f"unrecognized SDK call {path}",
                                  "may_write": True, "callee": path})
        values = [self._deref(a, state) for a in args]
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
                    state.effects.append(effect)
                    return "value", {"read": effect["id"]}
                if op in ("set", "remove"):
                    effect = {"effect": "write", "op": op, "durability": durability, "key": args[1]}
                    if op == "set":
                        effect["value"] = args[2]
                    if val_ty:
                        effect["ty"] = val_ty
                    state.effects.append(effect)
                    return "value", {"ctor": "tuple", "variant": None, "fields": {}}
                if op in ("extend_ttl", "extend_ttl_with_limits", "bump"):
                    state.effects.append({"effect": "ttl", "durability": durability,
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
                            state.effects.append(read_eff)
                            done = self._call_function(cid, [closure, {"read": read_eff["id"]}],
                                                       state, depth + 1, list(stack) + [cid])
                            if len(done) == 1 and done[0].outcome in ("return", None):
                                val = self._deref(done[0].ret, done[0])
                                state.effects.append({"effect": "write", "op": "set", "durability": durability,
                                                      "key": args[1], "value": val})
                                return "value", val
                state.effects.append({"effect": "opaque", "reason": f"storage operation {op}",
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
                    state.effects.append(effect)
                    return "value", {"token_result": effect["id"]}
        if path in (_ENV + "invoke_contract", _ENV + "try_invoke_contract"):
            effect = {"effect": "external_call", "contract": args[1] if len(args) > 1 else None,
                      "function": args[2] if len(args) > 2 else None, "args": args[3:], "id": len(state.effects),
                      "fallible": path.endswith("try_invoke_contract")}
            state.effects.append(effect)
            return "value", {"external_result": effect["id"]}
        if path.startswith(_ADDRESS + "require_auth"):
            state.effects.append({"effect": "auth", "address": args[0], "args": args[1:]})
            return "value", {"ctor": "tuple", "variant": None, "fields": {}}
        if path == _EVENTS:
            state.effects.append({"effect": "event", "topics": args[1] if len(args) > 1 else None,
                                  "data": args[2] if len(args) > 2 else None})
            return "value", {"ctor": "tuple", "variant": None, "fields": {}}
        if path == _EVENTS_PUBLISH_EVENT:
            ev = args[1] if len(args) > 1 else None
            state.effects.append({"effect": "event", "topics": ev, "data": ev})
            return "value", {"ctor": "tuple", "variant": None, "fields": {}}
        if path == _EVENT_TRAIT_PUBLISH:
            ev = args[0] if args else None
            state.effects.append({"effect": "event", "topics": ev, "data": ev})
            return "value", {"ctor": "tuple", "variant": None, "fields": {}}
        if path in _DEPLOY_BUILDERS:
            return "value", {"handle": "deployer_builder", "args": args[1:]}
        if path in _DEPLOY_OPS:
            effect = {"effect": "external_call", "contract": None,
                      "function": path.rsplit("::", 1)[-1], "args": args[1:], "id": len(state.effects),
                      "fallible": False}
            state.effects.append(effect)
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
        return dict(root=dict(def_id=fid, llbc_path=program.paths.get(fid)), params=params,
                    status="unsupported", issues=[str(error)], paths=None)
    paths, panics = [], extractor._panics
    for s in states:
        outcome = llbc_paths.classify_outcome(s)
        if outcome == "panic":
            panics += 1
            continue
        effects = [_close(e, s) for e in s.effects]
        paths.append(dict(conditions=[_close(c, s) for c in s.conditions], effects=effects,
                          result=_close(s.ret, s), outcome=outcome))
    issues = sorted({e["reason"] for p in paths for e in p["effects"] if e.get("effect") == "opaque"})
    status = "extracted" if len(paths) <= MAX_PATHS else "too_many_paths"
    if status == "too_many_paths":
        issues = sorted(set(issues) | {"more than 32 paths"})
    for k, p in enumerate(paths):
        p["index"] = k
    res = dict(root=dict(def_id=fid, llbc_path=program.paths.get(fid)), params=params, status=status,
               issues=issues, panicking_paths=panics, paths=paths if status == "extracted" else None)
    members = program.record_members()
    if members:
        res["record_members"] = members
    return res


def extract_llbc(data, roots):
    """{name: Endpoint} for root function ids {name: def_id} of one LLBC document."""
    program = _Program(data)
    return {name: endpoint(program, fid) for name, fid in roots.items()}


def extract(scan):
    """IR for every scanned endpoint whose native LLBC and dispatcher root resolve."""
    from . import helper_graph
    from .scan import scan_dispatchers, scan_dispatched_roots
    from .execution import CheckError, require
    out = {}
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
            try:
                dispatchers = scan_dispatchers(ep["name"], rows)
                require(len(dispatchers) == 1, "missing or ambiguous dispatcher")
                dispatcher = dispatchers[0]
                roots = scan_dispatched_roots(
                    ep["name"], [inventory.node(dispatcher["id"]) if r["id"] == dispatcher["id"] else r for r in rows])
                require(len(roots) == 1, "missing or ambiguous dispatcher target")
                row = endpoint(program, roots[0]["id"])
            except CheckError as error:
                row = dict(status="unavailable", issues=[f"root: {error}"], paths=None)
            row["llbc_sha256"] = pin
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
        return term["arg"]
    if "loop_item" in term:
        return term["loop_item"]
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


def _guard_text(cond, reads):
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
    return f"assert!({_term_str(a, reads)}{sym}{_term_str(b, reads)})"


def to_records(endpoint_row, path):
    """Convert one IR Path into a list of typed effect_records (SPEC §4)."""
    out, reads, entry_seq = [], {}, 0
    for cond in path.get("conditions", []):
        text = _guard_text(cond, reads)
        if text is not None:
            out.append(effect_records.Opaque(kind="guard", text=text))
    for eff in path.get("effects", []):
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
                            lifted_rhs, entry_seq = _lift_field_rhs(
                                _subst_entry(v_term["value"], entry_var), reads, pre_recs, entry_seq)
                            fval_str = _term_str(lifted_rhs, reads)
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
            summary = eff.get("summary") or {}
            per_item = summary.get("per_item_paths") or []
            if len(per_item) == 1:
                out.extend(to_records(endpoint_row, per_item[0]))
            else:
                out.append(effect_records.Opaque(kind="loop", text=f"for_each({eff.get('loop_id', 'loop')})"))
    return out


def _expand_loop_paths(path):
    """Expand any for_each loop summary with multiple per-item paths into flat paths."""
    loops = [e for e in path.get("effects", []) if e.get("effect") == "loop"
             and len((e.get("summary") or {}).get("per_item_paths") or []) > 1]
    if not loops:
        return [path]
    first = loops[0]
    out = []
    for sub in first["summary"]["per_item_paths"]:
        if sub.get("outcome") == "err":
            continue
        merged_effs = []
        for e in path.get("effects", []):
            if e is first:
                merged_effs.extend(sub.get("effects", []))
            else:
                merged_effs.append(e)
        out.append(dict(path, conditions=list(path.get("conditions", [])) + list(sub.get("conditions", [])),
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


def _text_accesses(analysis, name):
    row = (analysis or {}).get("endpoints", {}).get(name)
    if not analysis or analysis.get("status") != "supported" or not row:
        return None
    out = set()
    for effect in row.get("effects", []):
        if effect.get("op") in ("get", "has", "set", "remove"):
            out.add((effect["op"], effect["field"]))
    return out


def differential(ir, scan, resolved, closures, selected):
    """Per endpoint: same, llbc_only, text_only or both_differ over storage (op, field) pairs.

    text_only means the text reader has a result the extractor lost; the goal is zero.
    """
    from . import state_candidates
    rows, counts = {}, {}
    for target in selected:
        site = resolved.get(target, {})
        text = None
        if site.get("status") == "resolved":
            source = site["method"]
            if site.get("trait_impl") and source.startswith("fn"):
                source = "pub " + source
            try:
                text, _, _ = state_candidates.extract(source, target.split("::", 1)[1],
                                                      closures.get(target, {}), bool(site.get("guards")))
            except Exception as error:  # the text reader's own failure is its result
                text = dict(status="blocked", diagnostics=[f"{type(error).__name__}: {error}"], endpoints={})
        llbc = accesses(ir["endpoints"].get(target))
        mine = _text_accesses(text, target.split("::", 1)[1])
        if llbc is None and mine is None:
            verdict = "neither"
        elif mine is None:
            verdict = "llbc_only"
        elif llbc is None:
            verdict = "text_only"
        else:
            verdict = "same" if llbc == mine else ("llbc_superset" if mine <= llbc else "both_differ")
        rows[target] = dict(verdict=verdict, llbc=sorted(llbc) if llbc is not None else None,
                            text=sorted(mine) if mine is not None else None,
                            llbc_status=(ir["endpoints"].get(target) or {}).get("status"),
                            llbc_issues=(ir["endpoints"].get(target) or {}).get("issues"))
        counts[verdict] = counts.get(verdict, 0) + 1
    return dict(format=FORMAT + "-differential", counts=counts, endpoints=rows)
