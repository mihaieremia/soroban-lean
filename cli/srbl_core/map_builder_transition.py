"""Straight-line and Bool-guarded fresh or loaded map population from typed endpoint arguments."""
from . import transition_flow
from .storage_transition import Initializer, identifier, require

ADDRESS = "soroban_sdk::address::Address"


class Builder(Initializer):
    def ty(self, t):
        if t == transition_flow.BOOL:
            return "bool"
        return super().ty(t)

    def run(self, fn, const=False, arguments=None):
        if not const and self.flags:
            return transition_flow.run(self, fn, arguments)
        return super().run(fn, const, arguments)

    def check_argument(self, ty, value):
        raw = ty["Untagged"]
        if isinstance(raw, dict) and "Ref" in raw and raw["Ref"][2] == "Mut":
            require(value[0] == "receiver" and value[1][1] is self.entries and
                    self.ty(raw["Ref"][1]) == value[1][0], "mutable helper map mismatch")
            return
        if value[0] == "shared_map":
            require(isinstance(raw, dict) and "Ref" in raw and raw["Ref"][2] == "Shared",
                    "expected shared map parameter")
            value = value[1]
        super().check_argument(ty, value)

    def rhs(self, expr, local):
        if "Ref" in expr:
            ref = expr["Ref"]
            place = ref["place"]["kind"]
            indirect = "Projection" in place
            if indirect:
                base, op = place["Projection"]
                require(op == "Deref", "unsupported map projection")
                place = base["kind"]
            src = local[place["Local"]]
            if ref["kind"] in ("Mut", "TwoPhaseMut"):
                if indirect:
                    require(src[0] == "receiver", "invalid mutable reborrow")
                    return src
                require(self.entries is not None and src[1] is self.entries, "different map receiver")
                return ("receiver", src)
            if ref["kind"] == "Shared" and self.entries is not None:
                if src[0] in ("receiver", "shared_map"):
                    require(indirect, "nested map reference")
                    return ("shared_map", src[1])
                if src[1] is self.entries:
                    require(not indirect, "invalid map dereference")
                    return ("shared_map", src)
        if "Use" in expr and "Copy" in expr["Use"][0]:
            place = expr["Use"][0]["Copy"][0]
            value = local[place["kind"]["Local"]]
            require(place["ty"] == transition_flow.BOOL and value[0] == "bool", "unsupported copy")
            return value
        if "Use" in expr and "Move" in expr["Use"][0]:
            src = expr["Use"][0]["Move"]["kind"]["Local"]
            value = local.pop(src)
            require(type(value[1]) is int and value[0] in self.types, "unexpected move")
            return value
        return super().rhs(expr, local)

    def call(self, item, local, stmt):
        target = item["call"]["func"]["Regular"]
        fid = target["kind"]["Fun"]
        fn = self.decl("fun", fid)
        unwind = item["on_unwind"]["statements"]
        require(unwind[-1]["kind"] == "UnwindResume" and all(
            "StorageDead" in s["kind"] for s in unwind[:-1]), "effectful unwind")
        if fn["item_meta"]["is_local"]:
            args = [local.pop(a["Move"]["kind"]["Local"]) for a in item["call"]["args"]]
            require(sum(v[0] == "receiver" for v in args) <= 1, "multiple mutable map arguments")
            result = self.helper(fn, target, args, stmt)
            require(result[0] not in ("receiver", "shared_map"), "escaping map reference")
            return result
        name = self.method(fn)
        provenance = dict(callers=list(self.frames)) if len(self.frames) > 1 else {}
        if name in ("soroban_sdk::storage::Persistent::get", "core::option::Option::unwrap"):
            args = [local[a["Move"]["kind"]["Local"]] for a in item["call"]["args"]]
            types = target["generics"]["types"]
            actual = ["Never" if t == {"Untagged": "Never"} else self.ty(t) for t in types]
            ty = ("map", ADDRESS, self.record)
            self.calls.append(dict(callee=name, declaration=fid, statement=stmt["id"],
                                   span=stmt["span"]["Untagged"]["data"], **provenance))
            require(self.entries is None and not self.writes, "multiple maps")
            if name.endswith("::get"):
                receiver, key = args
                require(self.loaded is None and receiver == ("store", "persistent") and
                        actual == [key[0], ty, "Never", "soroban_env_common::val::ConversionError", "Never"],
                        "unexpected persistent map load")
                self.loaded = key
                return ("loaded", key)
            require(self.loaded is not None and args == [("loaded", self.loaded)] and actual == [ty],
                    "unwrap does not consume loaded map")
            self.entries = []
            return ty, self.entries
        if name != "soroban_sdk::map::Map::set":
            if name == "soroban_sdk::storage::Persistent::set":
                slot = item["call"]["args"][2]["Move"]["kind"]["Local"]
                require(local[slot][0] == "shared_map", "expected borrowed map for persistent save")
                local = {**local, slot: local[slot][1]}
            result = super().call(item, local, stmt)
            if name == "soroban_sdk::map::Map::new":
                require(self.loaded is None and self.entries is None and not self.writes, "multiple maps")
                self.entries = []
                return result[0], self.entries
            return result
        receiver, key, value = [local.pop(a["Move"]["kind"]["Local"]) for a in item["call"]["args"]]
        require(receiver[0] == "receiver" and not self.writes, "unexpected set receiver or order")
        ty, entries = receiver[1]
        types = target["generics"]["types"]
        actual = [self.ty(t) for t in types[:2]]
        errors = ["Never" if t == {"Untagged": "Never"} else self.ty(t) for t in types[2:]]
        require(errors == ["Never", "soroban_env_common::val::ConversionError", "Never"] * 2,
                "unexpected map conversion errors")
        require(entries is self.entries and ty == ("map", ADDRESS, value[0]) and
                actual == [key[0], value[0]] == [ADDRESS, self.record], "map specialization mismatch")
        require(all(type(arg[1]) is int and self.types[arg[1]] == arg[0] for arg in (key, value)),
                "expected argument pair")
        entries.append([key[1], value[1]])
        self.calls.append(dict(callee=name, declaration=fid, statement=stmt["id"],
                               span=stmt["span"]["Untagged"]["data"], arguments=entries[-1], **provenance))
        return ("unit", None)

    def extract(self, fn):
        guards = [i for i, t in enumerate(fn["signature"]["inputs"][1:]) if t == transition_flow.BOOL]
        if not guards:
            return self._path(fn, {})
        paths, calls = [], []
        first = None
        for valuation in transition_flow.alternatives(guards):
            scope = type(self)({"translated": self.data})
            scope.remaining = self.remaining
            result = scope._path(fn, dict(zip(guards, valuation)))
            self.remaining = scope.remaining
            write = result["writes"][0]
            if first is None:
                first = result
            require(first.get("loaded") == result.get("loaded") and
                    first["writes"][0]["key"] == write["key"] and
                    first["writes"][0]["value"][0] == write["value"][0], "different branch destinations")
            paths.append(dict(flags=list(valuation), decisions=scope.decisions, pairs=write["value"][1]))
            calls.extend(dict(c, flags=list(valuation)) for c in result["calls"])
        first["calls"] = calls
        first["writes"] = [dict(key=write["key"], durability=write["durability"],
                                value=(write["value"][0], dict(guards=guards, paths=paths)))]
        first["source"] = render(first)
        return first

    def _path(self, fn, flags):
        self.flags, self.decisions = flags, []
        endpoint = self.method(fn)
        env, *self.types = [self.ty(t) for t in fn["signature"]["inputs"]]
        require(env == "soroban_sdk::env::Env" and ADDRESS in self.types, "expected Env and Address")
        records = set(self.types) - {ADDRESS, "bool"}
        require(len(records) == 1, "expected one record type")
        self.record, = records
        require(isinstance(self.record, str) and self.record.startswith(endpoint.split("::")[0] + "::"),
                "unknown record namespace")
        self.frames = [fn["def_id"]]
        self.entries = None
        self.loaded = None
        args = [("env", None), *[(t, i) for i, t in enumerate(self.types)]]
        require(self.run(fn, arguments=args) == ("unit", None), "non-unit builder")
        require((self.entries or (flags and self.entries is not None)) and len(self.writes) == 1 and self.writes[0]["value"][1] is self.entries
                and self.writes[0]["durability"] == "persistent", "expected one populated persistent map")
        model = dict(format="srbl-map-builder-v1", endpoint=endpoint, declaration=fn["def_id"],
                     calls=self.calls, writes=self.writes, record=self.record, inputs=self.types, status="projection")
        if self.loaded is not None:
            require(self.loaded == self.writes[0]["key"], "loaded and saved keys differ")
            model["loaded"] = self.loaded
        return dict(model, source=render(model))


def lean_type(t, record):
    return {ADDRESS: "StellarAsset.Address", "bool": "Bool"}.get(t, record)


def render(model):
    w, = model["writes"]
    k, variant = w["key"]
    prefix = model["endpoint"].split("::")[0] + "::"
    require(k.startswith(prefix), "foreign key")
    key = "T_" + identifier(k[len(prefix):])
    record = "T_" + identifier(model["record"][len(prefix):])
    args = " ".join(f"(a{i} : {lean_type(t, record)})"
                    for i, t in enumerate(model["inputs"]))
    pairs = transition_flow.pair_term(w["value"][1])
    mixed = "import SorobanLean.SDK.MixedArguments\n" if "bool" in model["inputs"] else ""
    prepare = "" if "loaded" not in model else f"""
inductive Failure where
  | storage (error : HostError)
  | missing
  | mutation (error : Map.Error Empty)

def prepare (ctx : Context) (s : State) (updates : List (StellarAsset.Address × {record})) :
    Except Failure CollectionAbi.Entries :=
  match (target ctx).read s with
  | .error e => .error (.storage e)
  | .ok none => .error .missing
  | .ok (some xs) => (StoredMap.populate schema xs updates).mapError Failure.mutation
"""
    return f"""import CodecProof
{mixed}import SorobanLean.SDK.MapBuilder
import SorobanLean.SDK.CollectionProjection
import SorobanLean.SDK.WriteSequence
namespace RecordProof.Ledger
open SorobanLean.Host SorobanLean.Host.LedgerState SorobanLean.SDK SorobanLean.SDK.Invocation
open SorobanLean.SDK.TypedStorage SorobanLean.SDK.StorageCodecs SrblTypes

def target (ctx : Context) : TypedStorage.Cell {key} CollectionAbi.Entries :=
  ⟨ctx, .persistent, {key}.codec.toKeyCodec, StoredMap.outer, .v_{identifier(variant)}⟩
def schema := OrderedMap.schema ValCodec.address {record}.codec
def pairs {args} : List (StellarAsset.Address × {record}) := {pairs}
{prepare}end RecordProof.Ledger
"""


def binders(model):
    record = "T_" + identifier(model["record"].split("::")[-1])
    args = " ".join(f"(a{i} : {lean_type(t, record)})"
                    for i, t in enumerate(model["inputs"]))
    inputs = " ".join(f"a{i}" for i in range(len(model["inputs"])))
    return args, inputs


def initial(model):
    if "loaded" not in model:
        return "", "[]", "(fun _ => none)", "(StoredMap.empty schema)", ""
    record = "T_" + identifier(model["record"].split("::")[-1])
    entries = f"(OrderedMap.entries ValCodec.address {record}.codec xs)"
    assumptions = (f"    (xs : OrderedMap ValCodec.address {record})\n"
                   f"    (initial : (target ctx).read s = .ok (some {entries}))\n")
    return (assumptions, entries, "(fun k => xs.val.lookup k)",
            f"(OrderedMap.represents ValCodec.address {record}.codec xs)", "xs initial ")


def laws(model):
    args, inputs = binders(model)
    premise, start, previous, rep, extra = initial(model)
    operation = "prepare ctx s" if premise else "StoredMap.populate schema []"
    proof = f"""⟨(target ctx).set_readback (commit_run saved),
    StoredMap.populate_sound schema _ {rep} built⟩"""
    if premise:
        proof = f"""by
  simp only [prepare, initial] at built
  cases result : StoredMap.populate schema {start} (pairs {inputs}) with
  | error e => simp [result, Except.mapError] at built
  | ok output =>
    simp [result, Except.mapError] at built
    subst output
    exact ⟨(target ctx).set_readback (commit_run saved),
      StoredMap.populate_sound schema _ {rep} result⟩"""
    return f"""
namespace RecordProof.Ledger
open SorobanLean.Host SorobanLean.Host.LedgerState SorobanLean.SDK SorobanLean.SDK.Invocation
open SorobanLean.SDK.TypedStorage SorobanLean.SDK.StorageCodecs SrblTypes
theorem populated {args} (ctx : Context) (s t : State) (m : CollectionAbi.Entries)
{premise}    (built : {operation} (pairs {inputs}) = .ok m)
    (saved : runTx ((target ctx).set m) s = (.ok (), t)) :
    (target ctx).read t = .ok (some m) ∧
    StoredMap.Represents schema m ((pairs {inputs}).foldl StoredMap.replaceAt {previous}) :=
  {proof}

theorem failed_save (ctx : Context) (s t : State) (m : CollectionAbi.Entries) (e : HostError)
    (failed : runTx ((target ctx).set m) s = (.error e, t)) :
    (target ctx).read t = (target ctx).read s :=
  read_after_failure (target ctx) failed
"""

def chain(model, ns, arg_codec, ret_codec, slots, output):
    args, inputs = binders(model)
    premise, start, previous, rep, extra = initial(model)
    operation = "prepare ctx s" if premise else "StoredMap.populate schema []"
    body = render(model).split("namespace RecordProof.Ledger\n")[1].split("end RecordProof.Ledger")[0]
    proof = laws(model).split("namespace RecordProof.Ledger\n")[1]
    _, abi = abi_laws(model, slots, output)
    words = " ".join(f"w{i}" for i in range(len(slots)))
    decoding = "\n    ".join(f"(h{i} : {codec}.fromGuest frame w{i} = .ok a{i})"
                             for i, codec in enumerate(slots))
    hs = " ".join(f"h{i}" for i in range(len(slots)))
    lazy = "" if "loaded" not in model else raw_post(model) + f"""
theorem after_raw_write {args} (ctx : Context) (s t : State)
    (frame : GuestAbi.Frame) ({words} : Value.Word)
    {decoding}
    (before : CollectionAbi.Entries) (initial : (target ctx).read s = .ok (some before))
    (ordered : CollectionAbi.Ordered before)
    (committed : invokeWrite ctx s frame {words} = .returned Value.fromVoid frame t)
    (f : GuestAbi.Frame) (arg : Value.Word) :
    invokeRead ctx t f arg =
      GuestRead.invoke {arg_codec} {ret_codec}
        (fun owner => .ok (StoredMap.lookupAfter owner (pairs {inputs}) (lookup before owner))) f arg := by
  obtain ⟨m, built, saved⟩ := (abi_commit {inputs} ctx s frame {words} {hs} t).mp committed
  obtain ⟨load, selected, _⟩ := raw_post {inputs} ctx s t before m initial ordered built saved
  change (outerAccounts ctx).read t = .ok (some m) at load
  have same : readLedger ctx t =
      fun owner => .ok (StoredMap.lookupAfter owner (pairs {inputs}) (lookup before owner)) := by
    funext owner
    simp only [readLedger, load]
    exact congrArg Except.ok (selected owner)
  unfold invokeRead
  rw [same]
"""
    view = f"((pairs {inputs}).foldl StoredMap.replaceAt {previous}) owner"
    return f"""
namespace {ns}
{body}
{proof}
theorem return_populated {args} (ctx : Context) (s t : State) (m : CollectionAbi.Entries)
{premise}    (built : {operation} (pairs {inputs}) = .ok m)
    (saved : runTx ((target ctx).set m) s = (.ok (), t))
    (owner : StellarAsset.Address) (f : GuestAbi.Frame) (arg : Value.Word)
    (decoded : {arg_codec}.fromGuest f arg = .ok owner)
    (capacity : {view} = none ∨ (f.objects.length < 2^31 ∧ f.relative.length < 2^31)) :
    ∃ w g, invokeRead ctx t f arg = .returned w g ∧
      {ret_codec}.fromGuest g w = .ok ({view}) := by
  obtain ⟨load, rep⟩ := populated {inputs} ctx s t m {extra}built saved
  change (outerAccounts ctx).read t = .ok (some m) at load
  apply abi_readback ctx t owner _ _ f arg decoded capacity
  simp only [readLedger, load]
  exact congrArg Except.ok (rep.2 owner)
{abi}
theorem after_guest_write {args} (ctx : Context) (s t : State)
    (frame : GuestAbi.Frame) ({words} : Value.Word)
    {decoding}
{premise}    (committed : invokeWrite ctx s frame {words} = .returned Value.fromVoid frame t)
    (owner : StellarAsset.Address) (f : GuestAbi.Frame) (arg : Value.Word)
    (decoded : {arg_codec}.fromGuest f arg = .ok owner)
    (capacity : {view} = none ∨ (f.objects.length < 2^31 ∧ f.relative.length < 2^31)) :
    ∃ w g, invokeRead ctx t f arg = .returned w g ∧
      {ret_codec}.fromGuest g w = .ok ({view}) := by
  obtain ⟨m, built, saved⟩ := (abi_commit {inputs} ctx s frame {words} {hs} t).mp committed
  exact return_populated {inputs} ctx s t m {extra}built saved owner f arg decoded capacity
{lazy}end {ns}
"""

def loaded_laws(model):
    record = "T_" + identifier(model["record"].split("::")[-1])
    args, inputs = binders(model)
    premise = initial(model)[0]
    return f"""
theorem missing_map (ctx : Context) (s : State) (updates : List (StellarAsset.Address × {record}))
    (h : (target ctx).read s = .ok none) :
    prepare ctx s updates = .error .missing := by simp only [prepare, h]

theorem load_failure (ctx : Context) (s : State) (updates : List (StellarAsset.Address × {record}))
    (e : HostError) (h : (target ctx).read s = .error e) :
    prepare ctx s updates = .error (.storage e) := by simp only [prepare, h]

theorem untouched {args} (ctx : Context) (s t : State) (m : CollectionAbi.Entries)
{premise}    (built : prepare ctx s (pairs {inputs}) = .ok m)
    (saved : runTx ((target ctx).set m) s = (.ok (), t))
    (q : StellarAsset.Address) (outside : ∀ p ∈ pairs {inputs}, q ≠ p.1) :
    Map.get StoredMap.cmp {record}.codec.decode m (ValCodec.address.encode q) =
      .ok (xs.val.lookup q) := by
  have preserve : ∀ (ps : List (StellarAsset.Address × {record})) (v : StoredMap.View StellarAsset.Address {record}),
      (∀ p ∈ ps, q ≠ p.1) → (ps.foldl StoredMap.replaceAt v) q = v q := by
    intro ps
    induction ps with
    | nil => intros; rfl
    | cons p rest ih =>
      intro v miss
      rw [List.foldl_cons, ih _ (fun x mem => miss x (List.mem_cons_of_mem _ mem))]
      simp [StoredMap.replaceAt, miss p (by simp)]
  have found := (populated {inputs} ctx s t m xs initial built saved).2.2 q
  rw [preserve _ _ outside] at found
  exact found
"""


def abi_laws(model, slots, output):
    """Use the schema's actual slot bindings, including codecs shared with other endpoints."""
    args, inputs = binders(model)
    premise, _, previous, _, _ = initial(model)
    record = "T_" + identifier(model["record"].split("::")[-1])
    operation = "prepare ctx s" if premise else "StoredMap.populate schema []"
    error_type = "Failure" if premise else "Map.Error Empty"
    words = " ".join(f"w{i}" for i in range(len(slots)))
    params = f"(frame : GuestAbi.Frame) ({words} : Value.Word)"
    call = f"invokeWrite ctx s frame {words}"
    conditions, patterns, errors, names = [], [], [], []
    for i, codec in enumerate(slots):
        expression = f"{codec}.fromGuest frame w{i}"
        indent = "  " * (i + 1)
        patterns.extend([f"{indent}match {expression} with",
                         f"{indent}| .error e => .inputFailure {i} e",
                         f"{indent}| .ok a{i} =>"])
        name = f"reject_input_{i}"
        names.append(name)
        prior = " ".join(f"(a{j} : {lean_type(t, record)})"
                         for j, t in enumerate(model["inputs"][:i]))
        errors.append(f"""
theorem {name} (ctx : Context) (s : State) {params} {prior}
    {' '.join(conditions)} (e : HostError) (bad : {expression} = .error e) :
    {call} = .inputFailure {i} e := by
  simp only [invokeWrite, {''.join(f'h{j}, ' for j in range(i))}bad]
""")
        conditions.append(f"(h{i} : {expression} = .ok a{i})")
    patterns.append(f"{indent}  executeWrite ctx s frame (pairs {inputs})")
    hs = ", ".join(f"h{i}" for i in range(len(slots)))
    signature = f"{args} (ctx : Context) (s : State) {params}\n    " + "\n    ".join(conditions)
    laws = f"""
inductive WriteOutcome where
  | inputFailure (slot : Nat) (error : HostError)
  | buildFailure (error : {error_type})
  | saveFailure (error : HostError) (state : State)
  | exportFailure (error : HostError)
  | returned (word : Value.Word) (frame : GuestAbi.Frame) (state : State)

def executeWrite (ctx : Context) (s : State) (frame : GuestAbi.Frame)
    (updates : List (StellarAsset.Address × {record})) : WriteOutcome :=
  match {operation} updates with
  | .error e => .buildFailure e
  | .ok m =>
    match runTx ((target ctx).set m) s with
    | (.error e, t) => .saveFailure e t
    | (.ok (), t) =>
      match GuestAbi.encode frame ({output}.encode ()) with
      | .error e => .exportFailure e
      | .ok (word, next) => .returned word next t

def invokeWrite (ctx : Context) (s : State) {params} : WriteOutcome :=
{chr(10).join(patterns)}
{''.join(errors)}
theorem abi_commit {signature}
    (t : State) :
    {call} = .returned Value.fromVoid frame t ↔
      ∃ m, {operation} (pairs {inputs}) = .ok m ∧
        runTx ((target ctx).set m) s = (.ok (), t) := by
  have enc : GuestAbi.encode frame ({output}.encode ()) = .ok (Value.fromVoid, frame) := rfl
  simp only [invokeWrite, {hs}, executeWrite, enc]
  cases build : {operation} (pairs {inputs}) with
  | error => simp
  | ok m =>
    cases saved : runTx ((target ctx).set m) s with
    | mk r u => cases r <;> simp [saved]

theorem abi_post {signature}
    (t : State)
{premise}    (returned : {call} = .returned Value.fromVoid frame t) :
    {output}.fromGuest frame Value.fromVoid = .ok () ∧
    ∃ m, (target ctx).read t = .ok (some m) ∧
      StoredMap.Represents schema m ((pairs {inputs}).foldl StoredMap.replaceAt {previous}) := by
  obtain ⟨m, built, saved⟩ := (abi_commit {inputs} ctx s frame {words} {hs.replace(',', '')} t).mp returned
  have enc : GuestAbi.encode frame ({output}.encode ()) = .ok (Value.fromVoid, frame) := rfl
  exact ⟨({output}.guest_roundtrip () enc).1, m,
    populated {inputs} ctx s t m {'xs initial ' if premise else ''}built saved⟩

theorem abi_build_failure {signature}
    (e : {error_type}) (bad : {operation} (pairs {inputs}) = .error e) :
    {call} = .buildFailure e := by
  simp only [invokeWrite, {hs}, executeWrite, bad]

theorem abi_save_failure {signature}
    (m : CollectionAbi.Entries) (built : {operation} (pairs {inputs}) = .ok m)
    (t : State) (e : HostError) (bad : runTx ((target ctx).set m) s = (.error e, t)) :
    {call} = .saveFailure e t ∧ (target ctx).read t = (target ctx).read s := by
  refine ⟨?_, failed_save ctx s t m e bad⟩
  simp only [invokeWrite, {hs}, executeWrite, built, bad]
"""
    return names + ["abi_commit", "abi_post", "abi_build_failure", "abi_save_failure"], laws


def export_law(model, slots):
    """Derive all argument admissions from one export and the two handle limits."""
    args, inputs = binders(model)
    n = len(slots)
    words = [f"w{i}" for i in range(n)]
    values = ", ".join(f"{codec}.encode a{i}" for i, codec in enumerate(slots))
    cases, decode, boxed = [], [], []
    for i, (ty, codec) in enumerate(zip(model["inputs"], slots, strict=True)):
        cases.extend(["  cases ws", "  · simp at len", f"  rename_i w{i} ws"])
        decode.extend([f"  obtain ⟨head{i}, rest{i+1}⟩ := admitWords_cons rest{i}",
                       f"  have h{i} := {codec}.fromGuest_admitted a{i} head{i}"])
        boxed.append(f"    · exact address_boxed a{i}" if ty == ADDRESS else "    · exact map_boxed _")
    boxed_proof = f"""  have boxed : ∀ v ∈ [{values}], BoxedArgument v := by
    intro v member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with {' | '.join(['rfl'] * n)}
{chr(10).join(boxed)}
"""
    objects = values
    export = "export_arguments start _ boxed"
    overflow = "export_arguments_full start _ boxed"
    if "bool" in model["inputs"]:
        n -= model["inputs"].count("bool")
        objects = ", ".join(f"{codec}.encode a{i}" for i, codec in enumerate(slots)
                            if model["inputs"][i] != "bool")
        layout = []
        for i, t in enumerate(model["inputs"]):
            if t == "bool":
                layout.append(f".flag a{i}")
            elif t == ADDRESS:
                layout.append(f".boxed (address_boxed a{i})")
            else:
                layout.append(".boxed (map_boxed _)")
        term = " (".join(layout + [".nil"]) + ")" * len(layout)
        boxed_proof = f"  have boxed : ArgumentLayout [{values}] [{objects}] := {term}\n"
        export, overflow = "export_mixed start boxed", "export_mixed_full start boxed"
    return f"""
theorem abi_export {args} (start : GuestAbi.Frame)
    (objects : start.objects.length + {n} ≤ 2^31)
    (relative : start.relative.length + {n} ≤ 2^31) :
    ∃ {' '.join(words)} g,
      GuestAbi.encodeVec start [{values}] = .ok ([{', '.join(words)}], g) ∧
      g.objects = start.objects ++ [{objects}] ∧
      g.relative.length = start.relative.length + {n} ∧
      ∀ frame, GuestAbi.Extends g frame → ∀ ctx s,
        invokeWrite ctx s frame {' '.join(words)} = executeWrite ctx s frame (pairs {inputs}) := by
{boxed_proof}  obtain ⟨ws, g, exported, len, go, gr⟩ := {export} objects relative
{chr(10).join(cases)}
  simp at len
  subst ws
  refine ⟨{', '.join(words)}, g, exported, go, gr, ?_⟩
  intro frame ext ctx s
  have rest0 := admitWords_export exported ext
{chr(10).join(decode)}
  simp only [invokeWrite, {', '.join(f'h{i}' for i in range(len(slots)))}]

theorem abi_export_full {args} (start : GuestAbi.Frame)
    (full : 2^31 < start.objects.length + {n} ∨ 2^31 < start.relative.length + {n}) :
    GuestAbi.encodeVec start [{values}] = .error .unsupportedValue := by
{boxed_proof}  exact {overflow} (by simp) full
"""


def raw_post(model):
    args, inputs = binders(model)
    return f"""
theorem raw_post {args} (ctx : Context) (s t : State) (before after : CollectionAbi.Entries)
    (initial : (target ctx).read s = .ok (some before)) (ordered : CollectionAbi.Ordered before)
    (built : prepare ctx s (pairs {inputs}) = .ok after)
    (saved : runTx ((target ctx).set after) s = (.ok (), t)) :
    (target ctx).read t = .ok (some after) ∧
    (∀ q, Map.get StoredMap.cmp schema.value.decode after (schema.key.encode q) =
      StoredMap.lookupAfter q (pairs {inputs})
        (Map.get StoredMap.cmp schema.value.decode before (schema.key.encode q))) ∧
    (∀ q, (∀ p ∈ pairs {inputs}, q ≠ schema.key.encode p.1) →
      Map.get StoredMap.cmp (Except.ok (ε := HostError)) after q =
        Map.get StoredMap.cmp (Except.ok (ε := HostError)) before q) := by
  have step : StoredMap.populate schema before (pairs {inputs}) = .ok after := by
    simp only [prepare, initial] at built
    cases result : StoredMap.populate schema before (pairs {inputs}) with
    | error e => simp [result, Except.mapError] at built
    | ok m =>
      simp [result, Except.mapError] at built
      rw [built]
  exact ⟨(target ctx).set_readback (commit_run saved),
    StoredMap.populate_lookup schema _ ordered step,
    fun q outside => StoredMap.populate_frame schema _ ordered step q outside _⟩
"""


def accounting_laws(model, schema, slots):
    """Emit mathematical sums for every direct integer field without assigning protocol intent."""
    record_name = model["record"].split("::")[-1]
    record = "T_" + identifier(record_name)
    decl, = [d for d in schema["types"] if d["name"] == record_name]
    fields = []
    for field in decl.get("fields", []):
        ty = field["type"]
        if ty in ("i32", "i64", "i128", "I256"):
            cast = ".toInt"
        elif ty in ("u32", "u64", "u128", "U256"):
            cast = ".toNat"
        else:
            continue
        fields.append((identifier(field["name"]), cast))
    if not fields:
        return [], ""
    args, inputs = binders(model)
    words = " ".join(f"w{i}" for i in range(len(slots)))
    decoding = "\n    ".join(f"(h{i} : {codec}.fromGuest frame w{i} = .ok a{i})"
                             for i, codec in enumerate(slots))
    hs = " ".join(f"h{i}" for i in range(len(slots)))
    premise, start, _, _, _ = initial(model)
    xs = "xs" if premise else f"(⟨[], by decide⟩ : OrderedMap ValCodec.address {record})"
    source = f"""by
    simp only [prepare, initial] at built
    cases result : StoredMap.populate schema {start} (pairs {inputs}) with
    | error e => simp [result, Except.mapError] at built
    | ok m =>
      simp [result, Except.mapError] at built
      rw [built]""" if premise else "built"
    names, laws = [], []
    for field, cast in fields:
        name = "sum_" + field
        measure = "amount_" + field
        names.append(name)
        laws.append(f"""
def {measure} (row : {record}) : Int := row.f_{field}{cast}

theorem {name} {args} (ctx : Context) (s t : State)
    (frame : GuestAbi.Frame) ({words} : Value.Word)
    {decoding}
{premise}    (committed : invokeWrite ctx s frame {words} = .returned Value.fromVoid frame t) :
    ∃ (ys : OrderedMap ValCodec.address {record}) (delta : Int),
      (target ctx).read t = .ok (some (OrderedMap.entries ValCodec.address {record}.codec ys)) ∧
      StoredMap.fieldChange ValCodec.address {record}.codec {measure} {xs} (pairs {inputs}) = .ok delta ∧
      Map.sumBy {measure} ys.val = Map.sumBy {measure} {xs}.val + delta ∧
      ∀ prior current : Int, prior = Map.sumBy {measure} {xs}.val →
        (current = Map.sumBy {measure} ys.val ↔ current - prior = delta) := by
  obtain ⟨after, built, saved⟩ := (abi_commit {inputs} ctx s frame {words} {hs} t).mp committed
  have step : StoredMap.populate schema {start} (pairs {inputs}) = .ok after := {source}
  obtain ⟨ys, delta, eq, computed, total⟩ := StoredMap.field_sum ValCodec.address
    {record}.codec {measure} {xs} (pairs {inputs}) step
  refine ⟨ys, delta, ?_, computed, total, ?_⟩
  · rw [← eq]
    exact (target ctx).set_readback (commit_run saved)
  · intro prior current agree
    omega
""")
    return names, "".join(laws)
