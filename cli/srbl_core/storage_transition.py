"""Checked-shape LLBC projection for straight-line typed storage initializers.

Input is Charon's structured compiler output. Consumers must bind its digest,
the generated Lean, and a separately reviewed refinement to the same subject.
This projection alone is never evidence of correspondence.
"""
import re


class UnsupportedTransition(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise UnsupportedTransition(message)


def identifier(name):
    require(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name), "unsupported identifier")
    return name


def path(parts):
    return "::".join(identifier(part["Ident"][0]) for part in parts)


class Initializer:
    def __init__(self, doc):
        self.data = doc["translated"]
        self.writes = []
        self.calls = []
        self.pending = set()
        self.frames = []
        self.remaining = 100000

    def decl(self, group, index):
        require(type(index) is int and index >= 0, "invalid declaration index")
        item = self.data["trait_impls" if group == "trait_impl" else group + "_decls"][index]
        require(item["def_id"] == index, "declaration identity mismatch")
        return item

    def typename(self, index):
        return path(self.decl("type", index)["item_meta"]["name"])

    def method(self, fn):
        parts = fn["item_meta"]["name"]
        impl = parts[-2]["Impl"]["Ty"]
        require(impl["kind"] == "InherentImplBlock", "unsupported trait dispatch")
        owner = self.typename(impl["skip_binder"]["Untagged"]["Adt"]["id"])
        require(owner.rsplit("::", 1)[0] == path(parts[:-2]), "foreign impl")
        return owner + "::" + path(parts[-1:])

    def ty(self, t):
        t = t["Untagged"]
        if t == {"Scalar": {"Integer": {"Signed": "I128"}}}:
            return "i128"
        adt = t["Adt"]
        args = adt["generics"]
        require(not args["const_generics"] and not args["regions"], "generic storage type")
        name = self.typename(adt["id"])
        if name == "soroban_sdk::map::Map":
            k, v = args["types"]
            return ("map", self.ty(k), self.ty(v))
        require(not args["types"], "unsupported parameterized type")
        return name

    def constant(self, ref):
        require(not any(ref["generics"].values()), "generic global")
        g = self.decl("global", ref["id"])
        require(g["global_kind"] in ("NamedConst", "AnonConst"), "unsupported global")
        fun, args = g["value"]["Untagged"][0]["Call"]
        require(not args and not any(fun["generics"].values()), "computed global")
        fid = fun["kind"]["Fun"]
        require(fid not in self.pending, "recursive constant")
        self.pending.add(fid)
        value = self.run(self.decl("fun", fid), True)
        self.pending.remove(fid)
        return value

    def rhs(self, expr, local):
        if "Ref" in expr:
            ref = expr["Ref"]
            require(ref["kind"] == "Shared", "mutable reference")
            place = ref["place"]["kind"]
            if "Projection" in place:
                base, op = place["Projection"]
                require(op == "Deref", "unsupported projection")
                place = base["kind"]
            return local[place["Local"]]
        if "Use" in expr:
            operand, _ = expr["Use"]
            if "Read" in operand:
                return self.constant(operand["Read"]["kind"]["Global"])
            number, ty = operand["Const"]["Untagged"]
            kind, raw = number["Integer"]["Signed"]
            require(kind == "I128" and self.ty(ty) == "i128" and -(2**127) <= int(raw) < 2**127,
                    "invalid i128 literal")
            return ("i128", int(raw))
        agg, fields = expr["Aggregate"]
        ty, variant, field = agg["Adt"]
        require(not fields and field is None, "non-unit aggregate")
        if ty["builtin"] == "Tuple" and variant is None:
            return ("unit", None)
        require(type(variant) is int and variant >= 0, "invalid enum tag")
        item = self.decl("type", ty["id"])["kind"]["Enum"][variant]
        require(item["id"] == variant and not item["fields"], "non-unit variant")
        return (self.ty({"Untagged": {"Adt": ty}}), identifier(item["name"]))

    def check_argument(self, ty, value):
        raw = ty["Untagged"]
        if isinstance(raw, dict) and "Ref" in raw:
            _, ty, mode = raw["Ref"]
            require(mode == "Shared", "mutable helper reference")
            raw = ty["Untagged"]
        if isinstance(raw, dict) and raw.get("Adt", {}).get("builtin") == "Tuple":
            require(value == ("unit", None) and not raw["Adt"]["generics"]["types"], "non-unit helper tuple")
            return
        kind, payload = value
        expected = {"env": "soroban_sdk::env::Env", "storage": "soroban_sdk::storage::Storage"}.get(kind, kind)
        if kind == "store":
            expected = "soroban_sdk::storage::" + payload.title()
        require(self.ty(ty) == expected, "helper type mismatch")

    def specialize(self, fn, actual):
        """Close a local helper's free type variables and forwarded IntoVal clauses."""
        formal = fn["generics"]
        types, refs = actual["types"], actual["trait_refs"]
        require(not actual["const_generics"] and not formal["const_generics"]
                and not formal["trait_type_constraints"], "unsupported helper constraints")
        require([p["index"] for p in formal["types"]] == list(range(len(types))), "helper type arity mismatch")
        require([p["clause_id"] for p in formal["trait_clauses"]] == list(range(len(refs))),
                "helper bound arity mismatch")
        if not types and not refs:
            return fn, {}

        def substitute(node):
            if isinstance(node, list):
                return [substitute(x) for x in node]
            if not isinstance(node, dict):
                return node
            if set(node) == {"TypeVar"}:
                index = node["TypeVar"]["Free"]
                require(type(index) is int and 0 <= index < len(types), "unbound helper type")
                return types[index]["Untagged"]
            if "trait_decl_ref" in node and "Clause" in node["kind"]:
                var, binder = node["kind"]["Clause"]
                index = var["Free"]
                require(not binder["regions"] and type(index) is int and 0 <= index < len(refs),
                        "unbound helper clause")
                ref = refs[index]["skip_binder"]["Untagged"]
                require(substitute(node["trait_decl_ref"]) == ref["trait_decl_ref"],
                        "forwarded helper bound mismatch")
                return ref
            return {k: substitute(v) for k, v in node.items()}

        bindings = []
        for clause, operand in zip(formal["trait_clauses"], refs):
            expected = substitute(clause["trait_"]["skip_binder"])
            ref = operand["skip_binder"]["Untagged"]
            require(expected == ref["trait_decl_ref"], "helper bound mismatch")
            trait = self.decl("trait", expected["id"])
            require(path(trait["item_meta"]["name"]) == "soroban_sdk::env::IntoVal",
                    "unsupported helper trait")
            require("TraitImpl" in ref["kind"], "unresolved helper implementation")
            impl = self.decl("trait_impl", ref["kind"]["TraitImpl"]["id"])
            require(impl["impl_trait"]["id"] == expected["id"] and not impl["is_negative"],
                    "different helper implementation")
            impl_path = impl["item_meta"]["name"]
            require(path(impl_path[:-1]) == "soroban_sdk::env" and
                    impl_path[-1] == {"Impl": {"Trait": impl["def_id"]}}, "unexpected IntoVal implementation")
            applied = ref["kind"]["TraitImpl"]["generics"]["types"]
            params = impl["generics"]["types"]
            require(len(applied) == len(params), "implementation type arity mismatch")
            instantiated = []
            for slot in impl["impl_trait"]["generics"]["types"]:
                index = slot["Untagged"]["TypeVar"]["Free"]
                require(type(index) is int and 0 <= index < len(applied), "unbound implementation type")
                instantiated.append(applied[index])
            require(instantiated == expected["generics"]["types"], "implementation substitution mismatch")
            bindings.append(dict(trait=expected["id"], implementation=impl["def_id"]))
        closed = dict(fn, signature=substitute(fn["signature"]), body=substitute(fn["body"]))
        return closed, dict(type_arguments=types, conversion_bounds=bindings)

    def helper(self, callee, target, args, stmt):
        fid = callee["def_id"]
        parts = callee["item_meta"]["name"]
        name = self.method(callee) if "Impl" in parts[-2] else path(parts)
        require(fid not in self.frames and len(self.frames) < 64, "recursive or deep helper call")
        callee, bindings = self.specialize(callee, target["generics"])
        sig = callee["signature"]
        require(not sig["is_unsafe"] and not sig["is_variadic"], "unsupported helper signature")
        require(isinstance(callee["body"], dict) and "Structured" in callee["body"], "opaque helper " + name)
        require(len(sig["inputs"]) == len(args), "helper arity mismatch")
        for ty, value in zip(sig["inputs"], args):
            self.check_argument(ty, value)
        self.calls.append(dict(callee=name, declaration=fid, statement=stmt["id"],
                               span=stmt["span"]["Untagged"]["data"], callers=list(self.frames),
                               definition=callee["item_meta"]["span"]["Untagged"]["data"], **bindings))
        self.frames.append(fid)
        try:
            result = self.run(callee, arguments=args)
            self.check_argument(sig["output"], result)
            return result
        finally:
            self.frames.pop()

    def call(self, item, local, stmt):
        unwind = item["on_unwind"]["statements"]
        require(unwind[-1]["kind"] == "UnwindResume" and all(
            "StorageDead" in s["kind"] for s in unwind[:-1]), "effectful unwind")
        call = item["call"]
        target = call["func"]["Regular"]
        fid = target["kind"]["Fun"]
        callee = self.decl("fun", fid)
        args = [local[a["Move"]["kind"]["Local"]] for a in call["args"]]
        if callee["item_meta"]["is_local"]:
            return self.helper(callee, target, args, stmt)
        name = self.method(callee)
        types = target["generics"]["types"]
        site = dict(callee=name, declaration=fid, statement=stmt["id"], span=stmt["span"]["Untagged"]["data"])
        if len(self.frames) > 1:
            site["callers"] = list(self.frames)
        self.calls.append(site)
        if name == "soroban_sdk::map::Map::new" and args == [("env", None)]:
            return (("map", self.ty(types[0]), self.ty(types[1])), "empty")
        if name == "soroban_sdk::env::Env::storage" and args == [("env", None)]:
            return ("storage", None)
        for durability in ("persistent", "temporary", "instance"):
            if name == "soroban_sdk::storage::Storage::" + durability and args == [("storage", None)]:
                return ("store", durability)
            if name == "soroban_sdk::storage::" + durability.title() + "::set":
                receiver, key, value = args
                require(receiver == ("store", durability), "storage receiver mismatch")
                require((self.ty(types[0]), self.ty(types[1])) == (key[0], value[0]), "set type mismatch")
                self.writes.append(dict(site, durability=durability, key=key, value=value))
                return ("unit", None)
        raise UnsupportedTransition("unsupported call " + name)

    def run(self, fn, const=False, arguments=None):
        body = fn["body"]["Structured"]
        count = len(arguments) if arguments is not None else (0 if const else 1)
        require(fn["item_meta"]["is_local"] and body["locals"]["arg_count"] == count,
                "unsupported function signature")
        local = dict(enumerate(arguments or (), 1))
        if not const and arguments is None:
            self.frames = [fn["def_id"]]
            require(self.ty(body["locals"]["locals"][1]["ty"]) == "soroban_sdk::env::Env", "expected Env")
            local[1] = ("env", None)
        ops = body["body"]["statements"]
        self.remaining -= len(ops)
        require(self.remaining >= 0, "transition expansion limit reached")
        require(ops[-1]["kind"] == "Return", "missing final return")
        for stmt in ops[:-1]:
            op = stmt["kind"]
            require(isinstance(op, dict) and len(op) == 1, "unsupported control flow")
            if "StorageLive" in op or "StorageDead" in op:
                local.pop(next(iter(op.values())), None)
            elif "Borrowck" in op and "FakeRead" in op["Borrowck"]:
                continue
            elif "Assign" in op:
                dst, expr = op["Assign"]
                local[dst["kind"]["Local"]] = self.rhs(expr, local)
            elif "Call" in op and not const:
                c = op["Call"]
                local[c["dest"]["kind"]["Local"]] = self.call(c, local, stmt)
            else:
                raise UnsupportedTransition(f"statement {stmt['id']}: unsupported {next(iter(op))}")
        return local[0]


def render(writes, crate):
    """Emit indexed cells so repeated keys remain separate, ordered operations."""
    lines = ["import CodecProof", "import SorobanLean.SDK.OrderedWrites", "import SorobanLean.SDK.CollectionCodecs",
             "", "namespace RecordProof.Ledger", "open SorobanLean.Host.LedgerState",
             "open SorobanLean.SDK.TypedStorage SorobanLean.SDK.StorageCodecs SrblTypes", ""]
    def codec(name):
        require(isinstance(name, str) and name.startswith(crate + "::"), "unknown codec namespace")
        return "T_" + identifier(name[len(crate) + 2:])

    require(writes, "no writes")
    for i, write in enumerate(writes):
        kt, key = write["key"]
        k = codec(kt)
        ty, value = write["value"]
        if ty == "i128":
            t, vc, val = "BitVec 128", "ValCodec.i128Bits", str(value % (2**128))
        else:
            require(ty[:2] == ("map", "soroban_sdk::address::Address") and value == "empty",
                    "unsupported storage value")
            record = codec(ty[2])
            t = "OrderedMap ValCodec.address " + record
            vc = f"(ValCodec.sdkMap ValCodec.address {record}.codec)"
            val = "⟨[], by decide⟩"
        lines.extend([f"def cell{i} (ctx : Context) : Cell {k} ({t}) :=",
                      f"  ⟨ctx, .{write['durability']}, {k}.codec.toKeyCodec, {vc}, .v_{identifier(key)}⟩",
                      f"def value{i} : {t} := {val}", ""])
    lines.append("def initializeLedger (ctx : Context) : SorobanLean.SDK.Invocation.Action Unit :=")
    if len(writes) == 2:
        lines.append("  writePair (cell0 ctx) value0 (cell1 ctx) value1")
    else:
        lines.append("  do")
        lines.extend(f"    (cell{i} ctx).set value{i}" for i in range(len(writes)))
    return "\n".join(lines + ["", "end RecordProof.Ledger", ""])


def extract_initializer(doc, endpoint):
    """Resolve an exact inherent method path. Unknown constructs block the entire projection."""
    try:
        scope = Initializer(doc)
        candidates = []
        for fn in scope.data["fun_decls"]:
            if not fn or not fn["item_meta"]["is_local"]:
                continue
            parts = fn["item_meta"]["name"]
            if len(parts) >= 3 and parts[-1].get("Ident", [None])[0] == endpoint.split("::")[-1] and (
                    "Ty" in parts[-2].get("Impl", {})) and scope.method(fn) == endpoint:
                candidates.append(fn)
        require(len(candidates) == 1, "missing or ambiguous initializer " + endpoint)
        fn = candidates[0]
        require(scope.run(fn) == ("unit", None), "non-unit initializer")
        source = render(scope.writes, endpoint.split("::")[0])
        return dict(format="srbl-storage-transition-v1", endpoint=endpoint, declaration=fn["def_id"],
                    calls=scope.calls, writes=scope.writes, source=source, status="projection")
    except (IndexError, TypeError, KeyError, AttributeError, RecursionError, ValueError) as exc:
        if isinstance(exc, UnsupportedTransition):
            raise
        raise UnsupportedTransition(f"{endpoint}: unsupported LLBC shape ({exc})") from exc
