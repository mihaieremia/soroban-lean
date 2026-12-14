"""Straight-line fresh map population from typed endpoint arguments."""
from .storage_transition import Initializer, identifier, require

ADDRESS = "soroban_sdk::address::Address"


class Builder(Initializer):
    def rhs(self, expr, local):
        if expr.get("Ref", {}).get("kind") == "TwoPhaseMut":
            index = expr["Ref"]["place"]["kind"]["Local"]
            require(self.entries is not None and local[index][1] is self.entries, "different map receiver")
            return ("receiver", index)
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
        require(not fn["item_meta"]["is_local"], "unresolved builder helper")
        name = self.method(fn)
        if name != "soroban_sdk::map::Map::set":
            result = super().call(item, local, stmt)
            if name == "soroban_sdk::map::Map::new":
                require(self.entries is None and not self.writes, "multiple maps")
                self.entries = []
                return result[0], self.entries
            return result
        unwind = item["on_unwind"]["statements"]
        require(unwind[-1]["kind"] == "UnwindResume" and all(
            "StorageDead" in s["kind"] for s in unwind[:-1]), "effectful unwind")
        receiver, key, value = [local.pop(a["Move"]["kind"]["Local"]) for a in item["call"]["args"]]
        require(receiver[0] == "receiver" and not self.writes, "unexpected set receiver or order")
        ty, entries = local[receiver[1]]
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
                               span=stmt["span"]["Untagged"]["data"], arguments=entries[-1]))
        return ("unit", None)

    def extract(self, fn):
        endpoint = self.method(fn)
        env, *self.types = [self.ty(t) for t in fn["signature"]["inputs"]]
        require(env == "soroban_sdk::env::Env" and ADDRESS in self.types, "expected Env and Address")
        records = set(self.types) - {ADDRESS}
        require(len(records) == 1, "expected one record type")
        self.record, = records
        require(isinstance(self.record, str) and self.record.startswith(endpoint.split("::")[0] + "::"),
                "unknown record namespace")
        self.frames = [fn["def_id"]]
        self.entries = None
        args = [("env", None), *[(t, i) for i, t in enumerate(self.types)]]
        require(self.run(fn, arguments=args) == ("unit", None), "non-unit builder")
        require(self.entries and len(self.writes) == 1 and self.writes[0]["value"][1] is self.entries
                and self.writes[0]["durability"] == "persistent", "expected one populated persistent map")
        model = dict(format="srbl-map-builder-v1", endpoint=endpoint, declaration=fn["def_id"],
                     calls=self.calls, writes=self.writes, record=self.record, inputs=self.types, status="projection")
        return dict(model, source=render(model))


def render(model):
    w, = model["writes"]
    k, variant = w["key"]
    prefix = model["endpoint"].split("::")[0] + "::"
    require(k.startswith(prefix), "foreign key")
    key = "T_" + identifier(k[len(prefix):])
    record = "T_" + identifier(model["record"][len(prefix):])
    args = " ".join(f"(a{i} : {'StellarAsset.Address' if t == ADDRESS else record})"
                    for i, t in enumerate(model["inputs"]))
    pairs = ", ".join(f"(a{i}, a{j})" for i, j in w["value"][1])
    return f"""import CodecProof
import SorobanLean.SDK.MapBuilder
import SorobanLean.SDK.CollectionProjection
import SorobanLean.SDK.WriteSequence
namespace RecordProof.Ledger
open SorobanLean.Host SorobanLean.Host.LedgerState SorobanLean.SDK SorobanLean.SDK.Invocation
open SorobanLean.SDK.TypedStorage SorobanLean.SDK.StorageCodecs SrblTypes

def target (ctx : Context) : TypedStorage.Cell {key} CollectionAbi.Entries :=
  ⟨ctx, .persistent, {key}.codec.toKeyCodec, StoredMap.outer, .v_{identifier(variant)}⟩
def schema := OrderedMap.schema ValCodec.address {record}.codec
def pairs {args} : List (StellarAsset.Address × {record}) := [{pairs}]
end RecordProof.Ledger
"""


def binders(model):
    record = "T_" + identifier(model["record"].split("::")[-1])
    args = " ".join(f"(a{i} : {'StellarAsset.Address' if t == ADDRESS else record})"
                    for i, t in enumerate(model["inputs"]))
    inputs = " ".join(f"a{i}" for i in range(len(model["inputs"])))
    return args, inputs


def laws(model):
    args, inputs = binders(model)
    return f"""
namespace RecordProof.Ledger
open SorobanLean.Host SorobanLean.Host.LedgerState SorobanLean.SDK SorobanLean.SDK.Invocation
open SorobanLean.SDK.TypedStorage SorobanLean.SDK.StorageCodecs SrblTypes
theorem populated {args} (ctx : Context) (s t : State) (m : CollectionAbi.Entries)
    (built : StoredMap.populate schema [] (pairs {inputs}) = .ok m)
    (saved : runTx ((target ctx).set m) s = (.ok (), t)) :
    (target ctx).read t = .ok (some m) ∧
    StoredMap.Represents schema m ((pairs {inputs}).foldl StoredMap.replaceAt (fun _ => none)) :=
  ⟨(target ctx).set_readback (commit_run saved),
    StoredMap.populate_sound schema _ (StoredMap.empty schema) built⟩

theorem failed_save (ctx : Context) (s t : State) (m : CollectionAbi.Entries) (e : HostError)
    (failed : runTx ((target ctx).set m) s = (.error e, t)) :
    (target ctx).read t = (target ctx).read s :=
  read_after_failure (target ctx) failed
"""

def chain(model, ns, arg_codec, ret_codec):
    args, inputs = binders(model)
    body = render(model).split("namespace RecordProof.Ledger\n")[1].split("end RecordProof.Ledger")[0]
    proof = laws(model).split("namespace RecordProof.Ledger\n")[1]
    view = f"((pairs {inputs}).foldl StoredMap.replaceAt (fun _ => none)) owner"
    return f"""
namespace {ns}
{body}
{proof}
theorem return_populated {args} (ctx : Context) (s t : State) (m : CollectionAbi.Entries)
    (built : StoredMap.populate schema [] (pairs {inputs}) = .ok m)
    (saved : runTx ((target ctx).set m) s = (.ok (), t))
    (owner : StellarAsset.Address) (f : GuestAbi.Frame) (arg : Value.Word)
    (decoded : {arg_codec}.fromGuest f arg = .ok owner)
    (capacity : {view} = none ∨ (f.objects.length < 2^31 ∧ f.relative.length < 2^31)) :
    ∃ w g, invokeRead ctx t f arg = .returned w g ∧
      {ret_codec}.fromGuest g w = .ok ({view}) := by
  obtain ⟨load, rep⟩ := populated {inputs} ctx s t m built saved
  change (outerAccounts ctx).read t = .ok (some m) at load
  apply abi_readback ctx t owner _ _ f arg decoded capacity
  simp only [readLedger, load]
  exact congrArg Except.ok (rep.2 owner)
end {ns}
"""
