"""Direct SDK TTL operations with an explicit ABI-to-SDK argument permutation."""
from .storage_transition import Initializer, identifier, require

U32 = {"Untagged": {"Scalar": {"Integer": {"Unsigned": "U32"}}}}
CALLS = {f"soroban_sdk::storage::{d.title()}::{op}": (d, op)
         for d in ("persistent", "temporary", "instance")
         for op in ("extend_ttl", "extend_ttl_with_limits")
         if d != "temporary" or op == "extend_ttl"}


class Ttl(Initializer):
    def rhs(self, expr, local):
        if "Use" in expr and "Copy" in expr["Use"][0]:
            place = expr["Use"][0]["Copy"][0]
            value = local[place["kind"]["Local"]]
            require(place["ty"] == U32 and value[0] == "u32", "expected TTL word")
            return value
        return super().rhs(expr, local)

    def call(self, item, local, stmt):
        target = item["call"]["func"]["Regular"]
        fid = target["kind"]["Fun"]
        fn = self.decl("fun", fid)
        require(not fn["item_meta"]["is_local"], "unresolved TTL helper")
        name = self.method(fn)
        if name not in CALLS:
            return super().call(item, local, stmt)
        self.durability, self.operation = CALLS[name]
        unwind = item["on_unwind"]["statements"]
        require(unwind[-1]["kind"] == "UnwindResume" and all("StorageDead" in s["kind"] for s in unwind[:-1]),
                "effectful TTL unwind")
        receiver, *args = [local[a["Move"]["kind"]["Local"]] for a in item["call"]["args"]]
        require(receiver == ("store", self.durability), "different TTL receiver")
        types = target["generics"]["types"]
        if self.durability == "instance":
            require(not types, "unexpected instance key")
            self.key = None
        else:
            self.key = args.pop(0)
            require(len(types) == 2 and types[1] == {"Untagged": "Never"} and self.ty(types[0]) == self.key[0]
                    and self.key[0].startswith(self.data["crate_name"] + "::"), "unexpected TTL key")
        require(len(args) == (2 if self.operation == "extend_ttl" else 3) and
                all(t == "u32" for t, _ in args), "different TTL arguments")
        self.slots = [i for _, i in args]
        self.calls.append(dict(callee=name, declaration=fid, statement=stmt["id"],
                               span=stmt["span"]["Untagged"]["data"], arguments=self.slots))
        return ("ttl", None)


class WriteTtl(Ttl):
    def call(self, item, local, stmt):
        result = super().call(item, local, stmt)
        if result == ("ttl", None):
            require(self.writes and self.durability != "instance" and
                    self.writes[0]["key"] == self.key and self.writes[0]["durability"] == self.durability,
                    "expected renewal of the written data key")
            self.writes.append(dict(self.calls[-1], operation=self.operation, durability=self.durability,
                                    key=self.key, value=("ttl", self.slots)))
            return ("unit", None)
        require(result in (("storage", None), ("store", "persistent"), ("store", "temporary")) or
                (result == ("unit", None) and len(self.writes) == 1 and
                 self.writes[0]["value"] == ("i128", "input")), "expected one ABI write before renewals")
        return result


def project(doc, fn):
    env, *inputs = fn["signature"]["inputs"]
    if (len(inputs) >= 2 and inputs[0] == {"Untagged": {"Scalar": {"Integer": {"Signed": "I128"}}}}
            and all(t == U32 for t in inputs[1:])):
        scope = WriteTtl(doc)
        require(scope.ty(env) == "soroban_sdk::env::Env", "expected Env")
        scope.frames = [fn["def_id"]]
        result = scope.run(fn, arguments=[("env", None), ("i128", "input"),
                                          *(("u32", i) for i in range(1, len(inputs)))])
        out = fn["signature"]["output"]["Untagged"]["Adt"]
        require(result == ("unit", None) and len(scope.writes) >= 2 and
                out["builtin"] == "Tuple" and not out["generics"]["types"], "expected write and renewal")
        model = dict(format="srbl-ttl-v1", endpoint=scope.method(fn), declaration=fn["def_id"],
                     operation="set_and_extend", durability=scope.durability, key=scope.key,
                     inputs=len(inputs), slots=[w["arguments"] for w in scope.writes[1:]],
                     calls=scope.calls, writes=scope.writes, status="projection")
        return dict(model, source=render(model))
    if not inputs or not all(t == U32 for t in inputs):
        return None
    scope = Ttl(doc)
    require(scope.ty(env) == "soroban_sdk::env::Env", "expected Env")
    scope.frames = [fn["def_id"]]
    result = scope.run(fn, arguments=[("env", None), *(("u32", i) for i in range(len(inputs)))])
    out = fn["signature"]["output"]["Untagged"]["Adt"]
    require(result == ("ttl", None) and len(scope.calls) == 3 and not scope.writes and
            out["builtin"] == "Tuple" and not out["generics"]["types"], "expected one unit TTL operation")
    effect = dict(scope.calls[-1], operation=scope.operation, durability=scope.durability,
                  key=scope.key, value=("ttl", scope.slots))
    model = dict(format="srbl-ttl-v1", endpoint=scope.method(fn), declaration=fn["def_id"],
                 operation=scope.operation, durability=scope.durability, key=scope.key,
                 inputs=len(inputs), slots=scope.slots, calls=scope.calls, writes=[effect], status="projection")
    return dict(model, source=render(model))


def parameters(model):
    names = " ".join(f"a{i}" for i in range(model["inputs"]))
    if model["operation"] == "set_and_extend":
        return f"(a0 : BitVec 128) ({names.split(' ', 1)[1]} : UInt32)", names
    return f"({names} : UInt32)", names


def render(model):
    params, _ = parameters(model)
    if model["operation"] == "set_and_extend":
        key, variant = model["key"]
        ty = "T_" + identifier(key.split("::", 1)[1])
        extensions = []
        for w in model["writes"][1:]:
            tag = "threshold" if w["operation"] == "extend_ttl" else "limited"
            extensions.append("." + tag + " " + " ".join(f"a{i}" for i in w["arguments"]))
        return f"""import CodecProof
import SorobanLean.SDK.TypedTtlSequence
namespace RecordProof.Ledger
open SorobanLean.Host SorobanLean.Host.LedgerState SorobanLean.SDK
open SorobanLean.SDK.TypedStorage SorobanLean.SDK.StorageCodecs SrblTypes

def target (ctx : Context) : Cell {ty} (BitVec 128) :=
  ⟨ctx, .{model['durability']}, {ty}.codec.toKeyCodec, ValCodec.i128Bits, .v_{identifier(variant)}⟩

def extensions {params.split(') ', 1)[1]} : List ContractTtl.Extension := [{', '.join(extensions)}]
end RecordProof.Ledger
"""
    tag = "threshold" if model["operation"] == "extend_ttl" else "limited"
    ext = "." + tag + " " + " ".join(f"a{i}" for i in model["slots"])
    cell = ""
    if model["durability"] == "instance":
        request = "InstanceTtl.request ctx ext"
    else:
        key, variant = model["key"]
        ty = "T_" + identifier(key.split("::", 1)[1])
        cell = f"""
def target (ctx : Context) : Cell {ty} Unit :=
  ⟨ctx, .{model['durability']}, {ty}.codec.toKeyCodec, ValCodec.unit, .v_{identifier(variant)}⟩
"""
        request = ".data (target ctx).d ((target ctx).kc.encode (target ctx).key) ext"
    return f"""import CodecProof
import SorobanLean.SDK.TypedStorageLaws
import SorobanLean.SDK.WriteSequence
namespace RecordProof.Ledger
open SorobanLean.Host SorobanLean.Host.LedgerState SorobanLean.SDK
open SorobanLean.SDK.TypedStorage SorobanLean.SDK.StorageCodecs SrblTypes
{cell}
def extension {params} : ContractTtl.Extension := {ext}
def request (ctx : Context) (ext : ContractTtl.Extension) : FrameTtl.Request := {request}
def operation (ctx : Context) (ext : ContractTtl.Extension) :=
  Cell.change fun s => FrameTtl.step ctx s (request ctx ext)

end RecordProof.Ledger
"""


def plan(model, schema, codecs):
    name = model["endpoint"].split("::")[-1]
    functions = [f for f in schema["functions"] if f["name"] == name]
    count = model["inputs"]
    batch = model["operation"] == "set_and_extend"
    types = ["u32"] * count
    if batch:
        types[0] = "i128"
    bindings = codecs["abi_codecs"]
    require(len(functions) == 1 and [a["type"] for a in functions[0]["inputs"]] == types
            and functions[0]["outputs"] == [], "different TTL ABI")
    output = bindings[f"{name}::output:0"]
    params, args = parameters(model)
    ext = f"(extension {args})"
    run = f"runTx (operation ctx {ext}) s"
    if model["durability"] == "instance":
        slot = "(ContractTtl.slot (.instance ctx.contractId))"
        effect = f"""InstanceTtl.Extended ctx.time {ext} (s.contractTtl {slot}) (t.contractTtl {slot}) :=
  InstanceTtl.instance_deadline (Cell.change_success.mp (commit_run ok))"""
    else:
        effect = f"""InstanceTtl.Extended ctx.time {ext}
      (projectStorage s.contractTtl s.store (target ctx).slot) (t.store (target ctx).slot) :=
  (target ctx).extend_deadline (commit_run ok)"""
    if batch:
        ext = f"(extensions {args.split(' ', 1)[1]})"
        run = f"runTx ((target ctx).setAndExtend a0 {ext}) s"
    words = " ".join(f"w{i}" for i in range(count))
    admission, cases, rejected = [], [], []
    names = ["ttl_exact", "ttl_deadline", "ttl_failure", "ttl_return", "ttl_guest_failure"]
    for i in range(count):
        decode = f"{bindings[f'{name}::input:{i}']}.fromGuest f w{i}"
        indent = "  " * (i + 1)
        cases.extend([f"{indent}match {decode} with",
                      f"{indent}| .error e => (.error (.input {i} e), s)",
                      f"{indent}| .ok a{i} =>"])
        law = f"ttl_reject_{i}"
        names.append(law)
        prior = " ".join(f"(a{j} : {'BitVec 128' if types[j] == 'i128' else 'UInt32'})" for j in range(i))
        rejected.append(f"""
theorem {law} (ctx : Context) (s : State) (f : GuestAbi.Frame) ({words} : Value.Word)
    {prior} {' '.join(admission)} (e : HostError) (bad : {decode} = .error e) :
    invokeTtl ctx s f {words} = (.error (.input {i} e), s) := by
  simp only [invokeTtl, {''.join(f'h{j}, ' for j in range(i))}bad]
""")
        admission.append(f"(h{i} : {decode} = .ok a{i})")
    cases.extend([f"{indent}  match {run} with",
                  f"{indent}  | (.error e, t) => (.error (.step e), t)",
                  f"{indent}  | (.ok (), t) => ((GuestAbi.encode f ({output}.encode ())).mapError Failure.exportWord, t)"])
    hs = ", ".join(f"h{i}" for i in range(count))
    signature = f"(ctx : Context) (s t : State) {params} (f : GuestAbi.Frame) ({words} : Value.Word)\n    " + "\n    ".join(admission)
    laws = f"""
namespace RecordProof.Ledger
open SorobanLean.Host SorobanLean.Host.LedgerState SorobanLean.SDK SorobanLean.SDK.TypedStorage SrblTypes

"""
    if batch:
        laws += f"""
theorem ttl_exact (ctx : Context) (s t : State) {params}
    (ok : {run} = (.ok (), t)) :
    (target ctx).read t = .ok (some a0) ∧
    ∀ q, refOfSlot q = none → q ≠ (target ctx).slot → t.store q = s.store q := by
  obtain ⟨read, _, frame⟩ := (target ctx).setAndExtend_commit (by rfl) ok
  exact ⟨read, frame⟩

theorem ttl_deadline (ctx : Context) (s t : State) {params}
    (ok : {run} = (.ok (), t)) :
    ∃ old, (s.store (target ctx).slot).elim (ctx.storage.ttlForNewEntry (target ctx).d)
        SorobanLean.Host.Storage.Entry.liveUntilLedger = some old ∧
      ctx.time.sequence.toNat ≤ old.toNat ∧
      old.toNat ≤ ({ext}.foldl (InstanceTtl.deadline ctx.time) old).toNat ∧
      t.store (target ctx).slot = some ⟨(target ctx).vc.encode a0,
        some ({ext}.foldl (InstanceTtl.deadline ctx.time) old)⟩ :=
  ((target ctx).setAndExtend_commit (by rfl) ok).2.1

theorem ttl_failure (ctx : Context) (s t : State) {params} (e : HostError)
    (bad : {run} = (.error e, t)) :
    t.store = s.store ∧ t.contractTtl = s.contractTtl ∧
      (((target ctx).put a0 s = .error e ∧ t = rollbackChild s s) ∨
       ∃ mid staged prior ext suffix, (target ctx).put a0 s = .ok mid ∧
         {ext} = prior ++ ext :: suffix ∧
         ((target ctx).extendMany prior).run mid = (.ok (), staged) ∧
         FrameTtl.step ctx staged (.data (target ctx).d
           ((target ctx).kc.encode (target ctx).key) ext) = .error e ∧
         t = rollbackChild s staged) :=
  (target ctx).setAndExtend_rollback bad
"""
    else:
        laws += f"""
theorem ttl_exact (ctx : Context) (s : State) {params} :
    {run} = match FrameTtl.step ctx s (request ctx {ext}) with
    | .ok t => (.ok (), t)
    | .error e => (.error e, rollbackChild s s) := by
  unfold runTx operation
  rw [Cell.change_run]
  cases FrameTtl.step ctx s (request ctx {ext}) <;> rfl

theorem ttl_deadline (ctx : Context) (s t : State) {params}
    (ok : {run} = (.ok (), t)) :
    {effect}

theorem ttl_failure (ctx : Context) (s t : State) {params} (e : HostError)
    (bad : {run} = (.error e, t)) :
    FrameTtl.step ctx s (request ctx {ext}) = .error e ∧
    t = rollbackChild s s ∧ t.store = s.store ∧ t.contractTtl = s.contractTtl := by
  have unchanged := failed_storage bad
  rw [ttl_exact] at bad
  cases h : FrameTtl.step ctx s (request ctx {ext}) <;> simp [h] at bad
  obtain ⟨rfl, rfl⟩ := bad
  exact ⟨rfl, rfl, unchanged⟩

"""
    failed_state = "t" if batch else "rollbackChild s s"
    rollback = ("have unchanged := failed_storage bad" if batch else
                f"obtain ⟨_, state, unchanged⟩ := ttl_failure ctx s t {args} e bad")
    rewrite = "" if batch else ", state"
    laws += f"""
inductive Failure where
  | input (slot : Nat) (e : HostError)
  | step (e : HostError)
  | exportWord (e : HostError)

def invokeTtl (ctx : Context) (s : State) (f : GuestAbi.Frame) ({words} : Value.Word) :
    Except Failure (Value.Word × GuestAbi.Frame) × State :=
{chr(10).join(cases)}
{''.join(rejected)}
theorem ttl_return {signature}
    (ok : {run} = (.ok (), t)) :
    invokeTtl ctx s f {words} = (.ok (Value.fromVoid, f), t) ∧
    {output}.fromGuest f Value.fromVoid = .ok () := by
  have enc : GuestAbi.encode f ({output}.encode ()) = .ok (Value.fromVoid, f) := rfl
  refine ⟨?_, ({output}.guest_roundtrip () enc).1⟩
  simp only [invokeTtl, {hs}, ok, enc]
  rfl

theorem ttl_guest_failure {signature}
    (e : HostError) (bad : {run} = (.error e, t)) :
    invokeTtl ctx s f {words} = (.error (.step e), {failed_state}) ∧
    t.store = s.store ∧ t.contractTtl = s.contractTtl := by
  {rollback}
  refine ⟨?_, unchanged⟩
  simp only [invokeTtl, {hs}, bad{rewrite}]
"""
    return render(model), names, laws, (
        "Modeled i128 write and ordered data renewals on a restored ledger." if batch else
        "Modeled u32 guest admission, restored ledger and modeled TTL step. Instance requests target both instance and code.")
