"""Per-function execution paths over Charon's structured LLBC.

Every path is read off the translation Aeneas consumes: the branch
conditions are LLBC operands (versioned locals, constants, projections) and
the steps are the LLBC assignments and calls along that path. Nothing here
reads Rust source.

Calls are inlined unless they cross the opaque boundary (the SDK, the host
environment and the standard library, except `core::option` / `core::result`), so `?` (`Try::branch` / `FromResidual::from_residual`), `unwrap`
and `ok_or` take their meaning from their own LLBC bodies. Every other call
(soroban_sdk, the host) is an opaque step. A call to a function whose output
type is `Never`, or a `Panic` statement, ends the path as a failure.

Outcomes: `ok` (a return whose value is not `Err`), `err` (a return of
`Result::Err`: the host rolls back the whole call), `panic`, and `unknown_result`
(a `Result` return whose variant the path does not determine).

Loops are summarized: the paths of one iteration of the body, after havoc of
every place the body assigns or lends to a call, with the written-key family
(the storage writes one iteration can make) on the summary step. Any construct
outside the pinned format fails closed with a named reason.
"""
import json
import re

from .extraction import item_path

MAX_PATHS = 512
MAX_DEPTH = 12

_TY_KINDS = {"Adt", "Ref", "TypeVar", "Array", "Slice", "Scalar", "RawPtr", "FnPtr", "Never", "Str",
             "Literal", "TraitType", "DynTrait", "FnDef", "PtrMetadata", "Error"}
# Charon hash-conses constant expressions in one id space under these keys.
_CONST_KEYS = {"Const", "Constant", "branches", "value", "VTable"}
# The opaque boundary: the SDK, the host environment and the standard library
# stay opaque calls, except the Option / Result combinators behind `?`.
_OPAQUE_CRATES = re.compile(r"(soroban_sdk|soroban_env_\w+|core|alloc|std)$")
_INLINED_CORE = re.compile(r"core::(option|result)::")
_STORAGE_WRITE = re.compile(r"soroban_sdk::storage::\{soroban_sdk::storage::\w+\}::"
                            r"(set|remove|update|try_update|extend_ttl)$")
_R, _O, _C = "core::result::Result::", "core::option::Option::", "core::ops::control_flow::ControlFlow::"
# Variant semantics of the standard-library combinators whose LLBC bodies are
# opaque: for each input variant, the output variant, "panic", or a bool.
# A path whose argument variant is unknown splits on discr(argument).
_CORE = {
    "core::result::{core::result::Result}::branch": {_R + "Ok": ("variant", _C + "Continue"),
                                                     _R + "Err": ("variant", _C + "Break")},
    "core::option::{core::option::Option}::branch": {_O + "Some": ("variant", _C + "Continue"),
                                                     _O + "None": ("variant", _C + "Break")},
    "core::result::{core::result::Result}::from_residual": {None: ("variant", _R + "Err")},
    "core::option::{core::option::Option}::from_residual": {None: ("variant", _O + "None")},
    "core::option::{core::option::Option}::ok_or": {_O + "Some": ("variant", _R + "Ok"),
                                                    _O + "None": ("variant", _R + "Err")},
    "core::option::{core::option::Option}::ok_or_else": {_O + "Some": ("variant", _R + "Ok"),
                                                         _O + "None": ("variant", _R + "Err")},
    "core::option::{core::option::Option}::unwrap": {_O + "Some": None, _O + "None": "panic"},
    "core::option::{core::option::Option}::expect": {_O + "Some": None, _O + "None": "panic"},
    "core::result::{core::result::Result}::unwrap": {_R + "Ok": None, _R + "Err": "panic"},
    "core::result::{core::result::Result}::expect": {_R + "Ok": None, _R + "Err": "panic"},
    "core::result::{core::result::Result}::ok": {_R + "Ok": ("variant", _O + "Some"),
                                                 _R + "Err": ("variant", _O + "None")},
    "core::result::{core::result::Result}::err": {_R + "Ok": ("variant", _O + "None"),
                                                  _R + "Err": ("variant", _O + "Some")},
    "core::option::{core::option::Option}::is_some": {_O + "Some": ("bool", True), _O + "None": ("bool", False)},
    "core::option::{core::option::Option}::is_none": {_O + "Some": ("bool", False), _O + "None": ("bool", True)},
    "core::result::{core::result::Result}::is_ok": {_R + "Ok": ("bool", True), _R + "Err": ("bool", False)},
    "core::result::{core::result::Result}::is_err": {_R + "Ok": ("bool", False), _R + "Err": ("bool", True)},
}
_IGNORED = {"StorageLive", "StorageDead", "Borrowck", "Nop", "Drop"}


class Unsupported(Exception):
    """A construct the path enumeration does not follow: the caller must fail closed."""


class Program:
    """One pinned LLBC file: declarations, names and hash-consed tables."""

    def __init__(self, data):
        if "translated" in data:
            data = data["translated"]
        self.data = data
        self.types, self.spans, self.consts = {}, {}, {}
        self._tables(data)
        self.decls = {f["def_id"]: f for f in filter(None, data["fun_decls"])}
        self.type_decls = {t["def_id"]: t for t in filter(None, data.get("type_decls", []))}
        self.type_names = {i: "::".join(p["Ident"][0] for p in t["item_meta"]["name"] if "Ident" in p)
                           for i, t in self.type_decls.items()}
        selves = {impl["def_id"]: (impl["impl_trait"]["generics"]["types"] or [None])[0]
                  for impl in filter(None, data.get("trait_impls", []))}
        self.names = {i: item_path(f["item_meta"]["name"], self.type_names, self.types, selves)
                      for i, f in self.decls.items()}
        self.local_crates = {data.get("crate_name")} | set(data.get("options", {}).get("include") or [])
        self._writes = {}

    @classmethod
    def load(cls, path):
        with open(path) as handle:
            return cls(json.load(handle))

    def _tables(self, data):
        pending = [(data, None)]
        while pending:
            node, parent = pending.pop()
            if isinstance(node, dict):
                value = node.get("Value")
                if len(node) == 1 and isinstance(value, list) and len(value) == 2 and isinstance(value[0], int):
                    payload = value[1]
                    if (isinstance(payload, dict) and len(payload) == 1 and next(iter(payload)) in _TY_KINDS
                            or isinstance(payload, str) and payload in _TY_KINDS):
                        table = self.types
                    elif isinstance(payload, dict) and isinstance(payload.get("data"), dict):
                        table = self.spans
                    elif parent in _CONST_KEYS:
                        table = self.consts
                    else:
                        table = None
                    if table is not None:
                        if table.setdefault(value[0], payload) != payload:
                            raise Unsupported("conflicting hash-consed LLBC entries")
                pending.extend((v, k) for k, v in node.items())
            elif isinstance(node, list):
                pending.extend((v, parent) for v in node)

    def deref(self, node, table):
        """Unwrap Value / Deduplicated / Untagged against one table."""
        for _ in range(16):
            if not isinstance(node, dict) or len(node) != 1:
                return node
            key, value = next(iter(node.items()))
            if key == "Value" and isinstance(value, list) and len(value) == 2 and isinstance(value[0], int):
                node = value[1]
            elif key == "Deduplicated":
                if value not in table:
                    raise Unsupported(f"dangling hash-consed LLBC reference {value}")
                node = table[value]
            elif key == "Untagged":
                node = value
            else:
                return node
        raise Unsupported("hash-consed LLBC nesting")

    def line(self, span):
        span = self.deref(span, self.spans) if isinstance(span, dict) else None
        data = span.get("data") if isinstance(span, dict) else None
        return (data or {}).get("beg", {}).get("line")

    def crate(self, fun_id):
        return self.names[fun_id].split("::")[0]

    def inlinable(self, fun_id):
        decl = self.decls.get(fun_id)
        if not decl or not isinstance(decl.get("body"), dict) or "Structured" not in decl["body"]:
            return False
        return not _OPAQUE_CRATES.match(self.crate(fun_id)) or bool(_INLINED_CORE.match(self.names[fun_id]))

    def diverges(self, fun_id):
        output = self.decls[fun_id]["signature"].get("output")
        return self.deref(output, self.types) in ("Never", {"Never": None})

    def returns_result(self, fun_id):
        ty = self.deref(self.decls[fun_id]["signature"].get("output"), self.types)
        adt = ty.get("Adt") if isinstance(ty, dict) else None
        ident = adt.get("id") if isinstance(adt, dict) else None
        ident = ident.get("Adt") if isinstance(ident, dict) else ident
        return self.type_names.get(ident) == "core::result::Result"

    def variant(self, adt, index):
        decl = self.type_decls.get(adt)
        variants = (decl or {}).get("kind", {}).get("Enum") if decl else None
        name = variants[index]["name"] if variants and 0 <= index < len(variants) else str(index)
        return f"{self.type_names.get(adt, adt)}::{name}"

    def writes_storage(self, fun_id, stack=()):
        """The first storage write this function can reach through calls, else None."""
        if fun_id in self._writes:
            return self._writes[fun_id]
        name = self.names.get(fun_id, "")
        if _STORAGE_WRITE.search(name):
            return name
        if fun_id in stack or not self.inlinable(fun_id):
            return None
        found = None
        for callee in _callees(self.decls[fun_id]["body"]["Structured"]["body"]):
            found = found or self.writes_storage(callee, stack + (fun_id,))
        self._writes[fun_id] = found
        return found

    def find(self, suffix):
        """Function ids whose rendered path ends in `suffix`."""
        return sorted(i for i, n in self.names.items() if n == suffix or n.endswith("::" + suffix))


def _callees(block):
    pending = [block]
    while pending:
        node = pending.pop()
        if isinstance(node, dict):
            call = node.get("Call")
            if isinstance(call, dict) and isinstance(call.get("call"), dict):
                fun = call["call"].get("func", {}).get("Regular", {}).get("kind", {}).get("Fun")
                if isinstance(fun, int):
                    yield fun
            for key, value in node.items():
                if key != "on_unwind":
                    pending.append(value)
        elif isinstance(node, list):
            pending.extend(node)


class _State:
    """One partial path: steps, branch conditions, local versions and known variants."""

    def __init__(self):
        self.steps, self.conditions = [], []
        self.versions, self.known = {}, {}
        # (frame, local) of a reference -> (frame, local) root of the place it borrows.
        self.points = {}
        self.frames = 0

    def copy(self):
        other = _State()
        other.steps, other.conditions = list(self.steps), list(self.conditions)
        other.versions, other.known = dict(self.versions), dict(self.known)
        other.points = dict(self.points)
        other.frames = self.frames
        return other

    def bump(self, root):
        """A new version of `root` and of every place it (transitively) borrows."""
        seen = set()
        while root is not None and root not in seen:
            seen.add(root)
            self.versions[root] = self.versions.get(root, 0) + 1
            for key in [k for k in self.known if k[:2] == root]:
                del self.known[key]
            root = self.points.get(root)


class _Frame:
    def __init__(self, fun_id, index, depth, chain):
        self.fun_id, self.index, self.depth, self.chain = fun_id, index, depth, chain


class Paths:
    """Enumerate the paths of one function of a Program."""

    def __init__(self, program, max_paths=MAX_PATHS, max_depth=MAX_DEPTH):
        self.p, self.max_paths, self.max_depth = program, max_paths, max_depth

    # Terms -----------------------------------------------------------------

    def _local(self, frame, index, state):
        key = (frame.index, index)
        return dict(local=index, frame=frame.index, version=state.versions.get(key, 0))

    def place(self, place, frame, state):
        kind = place["kind"]
        if "Local" in kind:
            return self._local(frame, kind["Local"], state)
        if "Projection" in kind:
            base, elem = kind["Projection"]
            inner = self.place(base, frame, state)
            if elem == "Deref":
                return dict(deref=inner)
            if isinstance(elem, dict) and "Field" in elem:
                field = elem["Field"]
                return dict(field=field[1], of=inner, variant=_variant_of(field[0]))
            if isinstance(elem, dict) and ("Index" in elem or "Subslice" in elem):
                return dict(index=json.dumps(elem, sort_keys=True), of=inner)
            raise Unsupported(f"LLBC projection {elem}")
        if "Global" in kind:
            return dict(global_=self._global_name(kind["Global"]))
        raise Unsupported(f"LLBC place {next(iter(kind))}")

    def _global_name(self, ref):
        gid = (ref.get("Global") or ref).get("id") if isinstance(ref, dict) else None
        decl = next((g for g in filter(None, self.p.data.get("global_decls", [])) if g["def_id"] == gid), None)
        return "::".join(q["Ident"][0] for q in decl["item_meta"]["name"] if "Ident" in q) if decl else f"global#{gid}"

    def constant(self, node):
        value = self.p.deref(node, self.p.consts)
        if isinstance(value, list) and len(value) == 2:
            kind = value[0]
        else:
            kind = value
        if isinstance(kind, dict) and "Discriminant" in kind:
            ref, index = kind["Discriminant"]
            return dict(variant=self.p.variant(_adt_id(ref), index))
        if isinstance(kind, dict) and len(kind) == 1:
            key, inner = next(iter(kind.items()))
            if key in ("Bool", "Char", "Str"):
                return dict(literal=inner)
            if key == "Integer":
                return dict(literal=_integer(inner))
            if key == "Literal":
                return self.constant([inner, None])
        return dict(constant=json.dumps(kind, sort_keys=True)[:200])

    def operand(self, operand, frame, state):
        key, value = next(iter(operand.items()))
        if key in ("Move", "Copy", "Read"):
            return self.place(_operand_place(operand), frame, state)
        if key == "Const":
            return self.constant(value)
        raise Unsupported(f"LLBC operand {key}")

    def rvalue(self, rvalue, frame, state):
        key, value = next(iter(rvalue.items())) if isinstance(rvalue, dict) else (rvalue, None)
        if key == "Use":
            return self.operand(value[0] if isinstance(value, list) else value, frame, state)
        if key in ("Ref", "RawPtr"):
            return dict(ref=self.place(value["place"] if isinstance(value, dict) else value[0], frame, state))
        if key == "BinaryOp":
            op = value[0]
            return dict(op=op if isinstance(op, str) else next(iter(op)),
                        checked=None if isinstance(op, str) else next(iter(op.values())),
                        args=[self.operand(a, frame, state) for a in value[1:]])
        if key == "UnaryOp":
            op = value[0]
            return dict(op=op if isinstance(op, str) else next(iter(op)), args=[self.operand(value[1], frame, state)])
        if key == "Discriminant":
            return dict(discriminant=self.place(value, frame, state))
        if key == "Aggregate":
            kind, operands = value
            args = [self.operand(o, frame, state) for o in operands]
            if isinstance(kind, dict) and "Adt" in kind:
                ref, variant = kind["Adt"][0], kind["Adt"][1]
                adt = _adt_id(ref)
                name = self.p.variant(adt, variant) if variant is not None else self.p.type_names.get(adt, adt)
                return dict(construct=name, args=args)
            return dict(construct=next(iter(kind)) if isinstance(kind, dict) else kind, args=args)
        if key in ("Len", "NullaryOp", "Repeat", "ShallowInitBox"):
            return dict(op=key, raw=json.dumps(value, sort_keys=True)[:200])
        raise Unsupported(f"LLBC rvalue {key}")

    # Known variants ---------------------------------------------------------

    def _whole(self, place, frame):
        kind = place["kind"]
        return (frame.index, kind["Local"]) if "Local" in kind else None

    def _root(self, place, frame):
        while "Projection" in place["kind"]:
            place = place["kind"]["Projection"][0]
        return (frame.index, place["kind"]["Local"]) if "Local" in place["kind"] else None

    def _assign(self, place, frame, state, known=None):
        root = self._root(place, frame)
        whole = self._whole(place, frame)
        if root is not None:
            if whole is not None:
                # Rebinding a whole local: it no longer borrows what it did.
                state.points.pop(root, None)
                state.versions[root] = state.versions.get(root, 0) + 1
                for key in [k for k in state.known if k[:2] == root]:
                    del state.known[key]
            else:
                state.bump(root)
        if whole is not None and known is not None:
            state.known[whole] = known

    def _known_of_operand(self, operand, frame, state):
        key, value = next(iter(operand.items()))
        if key in ("Move", "Copy", "Read"):
            whole = self._whole(_operand_place(operand), frame)
            return state.known.get(whole) if whole else None
        if key == "Const":
            term = self.constant(value)
            if isinstance(term.get("literal"), bool):
                return ("bool", term["literal"])
        return None

    # Execution ---------------------------------------------------------------

    def run(self, fun_id):
        """Every path of `fun_id` with its outcome, conditions and steps."""
        decl = self.p.decls[fun_id]
        if not self.p.inlinable(fun_id) and self.p.crate(fun_id) not in self.p.local_crates:
            raise Unsupported(f"{self.p.names[fun_id]}: no local structured body")
        state = _State()
        frame = _Frame(fun_id, 0, 0, (fun_id,))
        results = []
        for end, outcome in self._block(decl["body"]["Structured"]["body"], frame, state):
            results.append(self._finish(fun_id, end, outcome, frame))
        return results

    def _finish(self, fun_id, state, outcome, frame):
        if outcome[0] == "return":
            known = state.known.get((frame.index, 0))
            if known and known[0] == "variant" and known[1] == "core::result::Result::Err":
                kind = "err"
            elif known and known[0] == "variant" and known[1] == "core::result::Result::Ok":
                kind = "ok"
            elif self.p.returns_result(fun_id):
                kind = "unknown_result"
            else:
                kind = "ok"
        elif outcome[0] == "fail":
            kind = "panic"
        else:
            raise Unsupported(f"{self.p.names[fun_id]}: {outcome[0]} escapes the function body")
        return dict(outcome=kind, reason=outcome[1] if outcome[0] == "fail" else None,
                    conditions=state.conditions, steps=state.steps)

    def _limit(self, results):
        if len(results) > self.max_paths:
            raise Unsupported(f"more than {self.max_paths} paths")

    def _block(self, block, frame, state):
        results = [(state, ("next",))]
        for statement in block["statements"]:
            following = []
            for current, outcome in results:
                if outcome[0] != "next":
                    following.append((current, outcome))
                else:
                    following.extend(self._statement(statement, frame, current))
            self._limit(following)
            results = following
        return results

    def _statement(self, statement, frame, state):
        kind = statement["kind"]
        name = kind if isinstance(kind, str) else next(iter(kind))
        value = None if isinstance(kind, str) else kind[name]
        line = self.p.line(statement.get("span"))
        if name in _IGNORED:
            return [(state, ("next",))]
        if name == "Assign":
            return [(self._do_assign(value, frame, state, line), ("next",))]
        if name == "Call":
            return self._call(value, frame, state, line)
        if name == "Switch":
            return self._switch(value, frame, state, line)
        if name == "Loop":
            return self._loop(value, frame, state, line)
        if name == "Return":
            return [(state, ("return",))]
        if name == "Break":
            return [(state, ("break", value))]
        if name == "Continue":
            return [(state, ("continue", value))]
        if name in ("Panic", "Abort"):
            reason = item_path(value["name"], self.p.type_names, self.p.types) if isinstance(value, dict) and \
                value.get("name") else name
            state = state.copy()
            state.steps.append(dict(panic=reason, line=line, frame=frame.index))
            return [(state, ("fail", f"panic {reason}"))]
        if name == "Assert":
            raise Unsupported(f"LLBC Assert statement at line {line}")
        raise Unsupported(f"LLBC statement {name} at line {line}")

    def _do_assign(self, value, frame, state, line):
        place, rvalue = value
        state = state.copy()
        term = self.rvalue(rvalue, frame, state)
        known = None
        rkey = next(iter(rvalue)) if isinstance(rvalue, dict) else None
        if rkey == "Use":
            operand = rvalue["Use"][0] if isinstance(rvalue["Use"], list) else rvalue["Use"]
            known = self._known_of_operand(operand, frame, state)
        elif rkey == "Aggregate" and "construct" in term and "::" in str(term["construct"]):
            kind = rvalue["Aggregate"][0]
            if isinstance(kind, dict) and "Adt" in kind and kind["Adt"][1] is not None:
                known = ("variant", term["construct"])
        if isinstance(term, dict) and term.get("checked") == "Panic":
            state.steps.append(dict(check=term["op"], args=term["args"], line=line, frame=frame.index))
        self._assign(place, frame, state, known)
        whole = self._whole(place, frame)
        if whole is not None and rkey in ("Ref", "RawPtr"):
            target = self._root(rvalue[rkey]["place"], frame)
            if target is not None:
                state.points[whole] = target
        elif whole is not None and rkey == "Use":
            operand = rvalue["Use"][0] if isinstance(rvalue["Use"], list) else rvalue["Use"]
            if next(iter(operand)) in ("Move", "Copy", "Read"):
                source = self._whole(_operand_place(operand), frame)
                if source in state.points:
                    state.points[whole] = state.points[source]
        state.steps.append(dict(assign=self.place(place, frame, state), value=term, line=line, frame=frame.index))
        return state

    def _call(self, value, frame, state, line):
        call = value["call"]
        func = call.get("func", {})
        regular = func.get("Regular") if isinstance(func, dict) else None
        fun_id = (regular or {}).get("kind", {}).get("Fun") if isinstance(regular, dict) else None
        dest = value["dest"]
        if fun_id is None or fun_id not in self.p.decls:
            target = json.dumps((regular or func).get("kind") if isinstance(regular or func, dict) else func,
                                sort_keys=True)[:160]
            state = state.copy()
            args = [self.operand(a, frame, state) for a in call["args"]]
            self._havoc_borrows(call["args"], frame, state)
            self._assign(dest, frame, state)
            state.steps.append(dict(call=None, unresolved=target, args=args, dest=self.place(dest, frame, state),
                                    line=line, frame=frame.index))
            return [(state, ("next",))]
        name = self.p.names[fun_id]
        if self.p.diverges(fun_id):
            state = state.copy()
            state.steps.append(dict(call=name, args=[self.operand(a, frame, state) for a in call["args"]],
                                    line=line, frame=frame.index))
            return [(state, ("fail", f"call to diverging {name}"))]
        if self.p.inlinable(fun_id):
            return self._inline(fun_id, call, dest, frame, state, line)
        if name in _CORE:
            return self._core(name, call, dest, frame, state, line)
        state = state.copy()
        args = [self.operand(a, frame, state) for a in call["args"]]
        self._havoc_borrows(call["args"], frame, state)
        self._assign(dest, frame, state)
        state.steps.append(dict(call=name, args=args, dest=self.place(dest, frame, state), line=line,
                                frame=frame.index))
        return [(state, ("next",))]

    def _havoc_borrows(self, operands, frame, state):
        """An opaque call may write through any reference it receives."""
        for operand in operands:
            if next(iter(operand)) in ("Move", "Copy", "Read"):
                whole = self._whole(_operand_place(operand), frame)
                if whole in state.points:
                    state.bump(state.points[whole])

    def _core(self, name, call, dest, frame, state, line):
        """A standard-library combinator with a fixed variant table (see _CORE)."""
        table = _CORE[name]
        args = [self.operand(a, frame, state) for a in call["args"]]
        if None in table:
            cases = [(None, table[None])]
        else:
            operand = call["args"][0]
            known = self._known_of_operand(operand, frame, state)
            if isinstance(args[0], dict) and "ref" in args[0]:
                known = None  # `&self` methods: the variant of the referent is not tracked.
            if known is not None:
                if known[0] != "variant" or known[1] not in table:
                    raise Unsupported(f"{name} on {known}")
                cases = [(known[1], table[known[1]])]
            else:
                cases = [(variant, result) for variant, result in table.items()]
        out = []
        for variant, result in cases:
            branch = state.copy()
            if variant is not None and len(cases) > 1:
                term = dict(discriminant=args[0]["ref"] if "ref" in args[0] else args[0])
                branch.conditions.append(dict(scrutinee=term, among=[dict(variant=variant)], holds=True,
                                              line=line, frame=frame.index, via=name))
                branch.steps.append(dict(branch=term, among=[dict(variant=variant)], holds=True, line=line,
                                         frame=frame.index, via=name))
                whole = self._whole(_operand_place(call["args"][0]), frame) \
                    if next(iter(call["args"][0])) in ("Move", "Copy", "Read") else None
                if whole is not None and "ref" not in args[0]:
                    branch.known[whole] = ("variant", variant)
            if result == "panic":
                branch.steps.append(dict(call=name, args=args, line=line, frame=frame.index))
                out.append((branch, ("fail", f"{name} on {variant}")))
                continue
            self._assign(dest, frame, branch, result)
            branch.steps.append(dict(call=name, args=args, dest=self.place(dest, frame, branch), line=line,
                                     frame=frame.index))
            out.append((branch, ("next",)))
        return out

    def _inline(self, fun_id, call, dest, frame, state, line):
        name = self.p.names[fun_id]
        if fun_id in frame.chain:
            raise Unsupported(f"recursive call to {name}")
        if frame.depth + 1 > self.max_depth:
            raise Unsupported(f"calls nest deeper than {self.max_depth} at {name}")
        body = self.p.decls[fun_id]["body"]["Structured"]
        state = state.copy()
        state.frames += 1
        inner = _Frame(fun_id, state.frames, frame.depth + 1, frame.chain + (fun_id,))
        arg_count = body["locals"]["arg_count"]
        if arg_count != len(call["args"]):
            raise Unsupported(f"{name}: argument count")
        state.steps.append(dict(enter=name, frame=inner.index, caller=frame.index, line=line))
        for k, operand in enumerate(call["args"], start=1):
            term = self.operand(operand, frame, state)
            known = self._known_of_operand(operand, frame, state)
            key = (inner.index, k)
            state.versions[key] = 1
            if known is not None:
                state.known[key] = known
            if next(iter(operand)) in ("Move", "Copy", "Read"):
                source = self._whole(_operand_place(operand), frame)
                if source in state.points:
                    state.points[key] = state.points[source]
            state.steps.append(dict(assign=dict(local=k, frame=inner.index, version=1), value=term,
                                    line=line, frame=inner.index))
        out = []
        for end, outcome in self._block(body["body"], inner, state):
            if outcome[0] == "return":
                end = end.copy()
                result = dict(local=0, frame=inner.index, version=end.versions.get((inner.index, 0), 0))
                known = end.known.get((inner.index, 0))
                self._assign(dest, frame, end, known)
                end.steps.append(dict(assign=self.place(dest, frame, end), value=result, line=line,
                                      frame=frame.index, leave=name))
                out.append((end, ("next",)))
            elif outcome[0] == "fail":
                out.append((end, outcome))
            else:
                raise Unsupported(f"{name}: {outcome[0]} escapes the function body")
        return out

    def _switch(self, value, frame, state, line):
        data, blocks = value["data"], value["branches"]
        scrutinee = data["scrutinee"]
        skey, sval = next(iter(scrutinee.items()))
        if skey == "Discriminant":
            term = dict(discriminant=self.place(sval, frame, state))
            whole = self._whole(sval, frame)
            known = state.known.get(whole) if whole else None
        elif skey == "Value":
            term = self.operand(sval, frame, state)
            known = self._known_of_operand(sval, frame, state)
            whole = self._whole(_operand_place(sval), frame) if next(iter(sval)) in ("Move", "Copy", "Read") else None
        else:
            raise Unsupported(f"LLBC switch scrutinee {skey}")
        if known is None:
            folded = evaluate(term, definitions(dict(steps=state.steps)))
            if folded is not None:
                known = ("bool", folded) if isinstance(folded, bool) else ("int", folded)
        cases = {}
        for pattern, index in data["branches"]:
            cases.setdefault(index, []).append(self.constant(pattern))
        every = [c for cs in cases.values() for c in cs]
        targets = [(index, cases[index], True) for index in sorted(cases)]
        if data.get("fallback") is not None:
            if data["fallback"] in cases:
                raise Unsupported("LLBC switch fallback shares a branch")
            targets.append((data["fallback"], every, False))
        if len(targets) != len(blocks) or sorted(t[0] for t in targets) != list(range(len(blocks))):
            raise Unsupported("LLBC switch branches do not match their blocks")
        out = []
        for index, patterns, holds in targets:
            decided = False
            if known is not None:
                value_known = dict(variant=known[1]) if known[0] == "variant" else dict(literal=known[1])
                if known[0] == "int" and not all("literal" in p for p in every):
                    value_known = None
                if value_known is not None:
                    if (value_known in patterns) != holds:
                        continue
                    decided = True
            if not decided and not self._consistent(term, patterns, holds, state):
                continue
            branch = state.copy()
            if not decided:
                branch.conditions.append(dict(scrutinee=term, among=patterns, holds=holds, line=line,
                                              frame=frame.index))
            branch.steps.append(dict(branch=term, among=patterns, holds=holds, line=line, frame=frame.index,
                                     decided=decided))
            if holds and len(patterns) == 1 and whole is not None and known is None:
                pattern = patterns[0]
                if "variant" in pattern:
                    branch.known[whole] = ("variant", pattern["variant"])
                elif isinstance(pattern.get("literal"), bool):
                    branch.known[whole] = ("bool", pattern["literal"])
            out.extend(self._block(blocks[index], frame, branch))
            self._limit(out)
        return out

    def _consistent(self, term, patterns, holds, state):
        """Whether `term ∈ patterns` (or its negation) can hold given the path's earlier conditions."""
        defs = definitions(dict(steps=state.steps))
        key = render(resolve(term, defs, depth=8))
        new = _fact(patterns, holds)
        for earlier in state.conditions:
            if render(resolve(earlier["scrutinee"], defs, depth=8)) != key:
                continue
            old = _fact(earlier["among"], earlier["holds"])
            if old[0] == "is" and new[0] == "is" and old[1] != new[1]:
                return False
            if old[0] == "is" and new[0] == "not" and old[1] in new[1]:
                return False
            if old[0] == "not" and new[0] == "is" and new[1] in old[1]:
                return False
        return True

    def _loop(self, block, frame, state, line):
        """One summarized iteration after havoc of everything the body may change.

        The summary step lists the written-key family: every storage write one
        iteration can make, with its key and value terms over the havocked
        locals. Steps of the iteration are representative, not executed once:
        each carries the line of every loop it is inside.
        """
        havoc = state.copy()
        roots = set(self._assigned(block, frame))
        for root in list(roots) + self._borrowed_args(block, frame):
            if root in havoc.points:
                roots.add(havoc.points[root])
        for root in sorted(roots):
            havoc.bump(root)
        summary = dict(loop=line, frame=frame.index, writes=[],
                       havoc=[dict(local=k[1], frame=k[0], version=havoc.versions[k]) for k in sorted(roots)])
        havoc.steps.append(summary)
        start = len(havoc.steps)
        out, seen = [], set()
        for end, outcome in self._block(block, frame, havoc):
            for step in end.steps[start:]:
                loops = step.setdefault("loops", [])
                if not loops or loops[-1] != line:
                    loops.append(line)
                if step.get("call") and _STORAGE_WRITE.search(step["call"]):
                    key = json.dumps([step["call"], step["args"]], sort_keys=True)
                    if key not in seen:
                        seen.add(key)
                        defs = definitions(dict(steps=end.steps))
                        summary["writes"].append(dict(call=step["call"], args=step["args"], line=step["line"],
                                                      resolved=[resolve(a, defs, depth=6) for a in step["args"]]))
            if outcome[0] == "break":
                out.append((end, ("next",) if outcome[1] == 0 else ("break", outcome[1] - 1)))
            elif outcome[0] == "continue":
                if outcome[1] == 0:
                    # Another iteration: covered by the havoc, so this path is not an exit.
                    continue
                out.append((end, ("continue", outcome[1] - 1)))
            elif outcome[0] == "next":
                raise Unsupported(f"loop at line {line} falls through its body")
            else:
                out.append((end, outcome))
        if not any(o == ("next",) for _, o in out) and not any(o[0] in ("return", "fail") for _, o in out):
            raise Unsupported(f"loop at line {line} has no exit")
        return out

    def _borrowed_args(self, block, frame):
        """Locals passed as call arguments in a block (references an opaque call may write through)."""
        found = []
        for node in _walk_statements(block):
            kind = node.get("kind")
            if isinstance(kind, dict) and isinstance(kind.get("Call"), dict):
                for operand in kind["Call"]["call"]["args"]:
                    if next(iter(operand)) in ("Move", "Copy", "Read"):
                        whole = self._whole(_operand_place(operand), frame)
                        if whole:
                            found.append(whole)
        return found

    def _assigned(self, block, frame):
        keys, pending = set(), [block]
        while pending:
            node = pending.pop()
            if isinstance(node, dict):
                kind = node.get("kind")
                if isinstance(kind, dict) and "Assign" in kind:
                    root = self._root(kind["Assign"][0], frame)
                    if root:
                        keys.add(root)
                elif isinstance(kind, dict) and "Call" in kind and isinstance(kind["Call"], dict):
                    root = self._root(kind["Call"]["dest"], frame)
                    if root:
                        keys.add(root)
                for key, value in node.items():
                    if key != "on_unwind":
                        pending.append(value)
            elif isinstance(node, list):
                pending.extend(node)
        return keys


def _walk_statements(block):
    pending = [block]
    while pending:
        node = pending.pop()
        if isinstance(node, dict):
            if "kind" in node:
                yield node
            pending.extend(v for k, v in node.items() if k != "on_unwind")
        elif isinstance(node, list):
            pending.extend(node)


def _fact(patterns, holds):
    """("is", value) or ("not", values) for a branch condition; a bool test normalizes to "is"."""
    keys = [json.dumps(p, sort_keys=True) for p in patterns]
    if len(patterns) == 1 and isinstance(patterns[0].get("literal"), bool):
        value = patterns[0]["literal"] if holds else not patterns[0]["literal"]
        return ("is", json.dumps(dict(literal=value), sort_keys=True))
    if holds and len(keys) == 1:
        return ("is", keys[0])
    return ("not", set(keys)) if not holds else ("among", set(keys))


def _operand_place(operand):
    """The place of a Move / Copy / Read operand (Copy carries its Copy impl alongside)."""
    value = next(iter(operand.values()))
    return value[0] if isinstance(value, list) else value


def _adt_id(ref):
    ident = ref.get("id") if isinstance(ref, dict) else None
    if isinstance(ident, dict):
        ident = ident.get("Adt")
    if not isinstance(ident, int):
        raise Unsupported(f"LLBC type reference {json.dumps(ref)[:80]}")
    return ident


def _variant_of(field_kind):
    if isinstance(field_kind, dict) and "Adt" in field_kind:
        adt = field_kind["Adt"]
        return adt[1] if isinstance(adt, list) and len(adt) > 1 else None
    return None


def _integer(value):
    if isinstance(value, dict) and len(value) == 1:
        inner = next(iter(value.values()))
        if isinstance(inner, list) and len(inner) == 2:
            return int(inner[1])
    return value


def definitions(path):
    """(local, frame, version) -> the term the path assigned it."""
    out = {}
    for step in path["steps"]:
        target = step.get("assign")
        if isinstance(target, dict) and "local" in target:
            out[(target["local"], target["frame"], target["version"])] = step["value"]
    return out


_COMPARE = {"Eq": lambda a, b: a == b, "Ne": lambda a, b: a != b, "Lt": lambda a, b: a < b,
            "Le": lambda a, b: a <= b, "Gt": lambda a, b: a > b, "Ge": lambda a, b: a >= b}


def evaluate(term, defs, depth=8):
    """The bool or int a term is constant to along a path, else None."""
    if depth == 0 or not isinstance(term, dict):
        return None
    if "literal" in term:
        value = term["literal"]
        return value if isinstance(value, (bool, int)) else None
    if "local" in term:
        found = defs.get((term["local"], term["frame"], term["version"]))
        return evaluate(found, defs, depth - 1) if found is not None else None
    if term.get("op") in _COMPARE and len(term.get("args", [])) == 2:
        a, b = (evaluate(x, defs, depth - 1) for x in term["args"])
        if a is None or b is None or isinstance(a, bool) != isinstance(b, bool):
            return None
        return _COMPARE[term["op"]](a, b)
    if term.get("op") == "Not" and len(term.get("args", [])) == 1:
        a = evaluate(term["args"][0], defs, depth - 1)
        return (not a) if isinstance(a, bool) else None
    return None


def resolve(term, defs, depth=4):
    """Substitute path definitions into a term, a few levels deep."""
    if depth == 0 or not isinstance(term, dict):
        return term
    if "local" in term:
        found = defs.get((term["local"], term["frame"], term["version"]))
        return resolve(found, defs, depth - 1) if found is not None else term
    return {k: (resolve(v, defs, depth) if isinstance(v, dict) else
                [resolve(x, defs, depth) for x in v] if isinstance(v, list) else v) for k, v in term.items()}


def render(term):
    """A compact, deterministic text form of a term (for reports and diffs)."""
    if not isinstance(term, dict):
        return json.dumps(term)
    if "local" in term:
        return f"_{term['local']}@{term['frame']}.{term['version']}"
    if "deref" in term:
        return f"*{render(term['deref'])}"
    if "field" in term:
        return f"{render(term['of'])}.{term['field']}"
    if "discriminant" in term:
        return f"discr({render(term['discriminant'])})"
    if "variant" in term:
        return term["variant"]
    if "literal" in term:
        return json.dumps(term["literal"])
    if "ref" in term:
        return f"&{render(term['ref'])}"
    if "construct" in term:
        return f"{term['construct']}({', '.join(render(a) for a in term['args'])})"
    if "op" in term and "args" in term:
        return f"{term['op']}({', '.join(render(a) for a in term['args'])})"
    if "global_" in term:
        return term["global_"]
    return json.dumps(term, sort_keys=True)[:120]


def summary(program, fun_id, **options):
    """Paths of one function, or the named reason they cannot be enumerated."""
    try:
        paths = Paths(program, **options).run(fun_id)
    except Unsupported as error:
        return dict(function=program.names[fun_id], status="unsupported", reason=str(error))
    return dict(function=program.names[fun_id], status="enumerated", paths=paths)


def main(argv=None):
    import argparse
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("llbc")
    parser.add_argument("function", nargs="+", help="function path suffix")
    parser.add_argument("--steps", action="store_true")
    args = parser.parse_args(argv)
    program = Program.load(args.llbc)
    for suffix in args.function:
        for fun_id in program.find(suffix):
            result = summary(program, fun_id)
            print(result["function"], result["status"], result.get("reason") or "")
            for path in result.get("paths", []):
                defs = definitions(path)
                conds = " ∧ ".join(("" if c["holds"] else "¬") + f"{render(resolve(c['scrutinee'], defs))}∈"
                                   f"{{{', '.join(render(p) for p in c['among'])}}}" for c in path["conditions"])
                calls = [s["call"] or s.get("unresolved") for s in path["steps"] if "call" in s]
                print(f"  {path['outcome']:15} {path['reason'] or ''} if {conds or 'true'}")
                if args.steps:
                    print("    calls:", calls)


if __name__ == "__main__":
    main()
