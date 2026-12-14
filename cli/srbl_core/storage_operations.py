"""Direct zero-argument SDK storage calls with checked return flow and concrete key codecs."""
from .codec_generator import _SCALARS
from .storage_transition import Initializer, UnsupportedTransition, identifier, require

_DURABILITY = ("persistent", "temporary", "instance")
_CALLS = {f"soroban_sdk::storage::{d.title()}::{op}": (d, op)
          for d in _DURABILITY for op in ("has", "get", "remove")}


class Operation(Initializer):
    operation = None

    def value_type(self, ty):
        scalar = ty["Untagged"].get("Scalar")
        if scalar == "Bool":
            return "bool"
        if scalar:
            sign, bits = next(iter(scalar["Integer"].items()))
            require(sign in ("Signed", "Unsigned") and bits in
                    (("I32", "I64", "I128") if sign == "Signed" else ("U32", "U64", "U128")),
                    "unsupported storage scalar")
            return bits.lower()
        name = self.ty(ty)
        if name == "soroban_sdk::address::Address":
            return "Address"
        require(isinstance(name, str) and name.startswith(self.data["crate_name"] + "::"),
                "unsupported storage record")
        return identifier(name.split("::", 1)[1])

    def call(self, item, local, stmt):
        target = item["call"]["func"]["Regular"]
        fid = target["kind"]["Fun"]
        fn = self.decl("fun", fid)
        if fn["item_meta"]["is_local"]:
            return super().call(item, local, stmt)
        name = self.method(fn)
        if name not in _CALLS:
            return super().call(item, local, stmt)
        require(not self.operation and len(self.frames) == 1, "expected one direct storage operation")
        self.durability, self.operation = _CALLS[name]
        unwind = item["on_unwind"]["statements"]
        require(unwind[-1]["kind"] == "UnwindResume" and all("StorageDead" in s["kind"] for s in unwind[:-1]),
                "effectful storage unwind")
        receiver, self.key = [local[a["Move"]["kind"]["Local"]] for a in item["call"]["args"]]
        types = target["generics"]["types"]
        require(receiver == ("store", self.durability) and self.ty(types[0]) == self.key[0],
                "different storage receiver or key")
        require(self.key[0].startswith(self.data["crate_name"] + "::"), "expected local enum key")
        site = dict(callee=name, declaration=fid, statement=stmt["id"], span=stmt["span"]["Untagged"]["data"])
        self.calls.append(site)
        self.value = "()"
        if self.operation == "get":
            require(len(types) == 5 and types[2] == types[4] == {"Untagged": "Never"} and self.ty(types[3]) in
                    ("soroban_env_common::error::Error", "soroban_env_common::val::ConversionError"),
                    "unsupported storage conversion")
            self.value = self.value_type(types[1])
            return ("get", types[1])
        require(len(types) == 2 and types[1] == {"Untagged": "Never"}, "unsupported key conversion")
        return (self.operation, None)


def project(doc, fn):
    if len(fn["signature"]["inputs"]) != 1:
        return None
    scope = Operation(doc)
    try:
        returned = scope.run(fn)
    except (KeyError, TypeError, IndexError, AttributeError, ValueError) as exc:
        if not scope.operation:
            return None  # The existing initializer projector checks other zero-input methods.
        raise UnsupportedTransition(f"unresolved storage operation: {exc}") from exc
    if not scope.operation:
        return None
    op = scope.operation
    require(not scope.writes and len(scope.calls) == 3 and returned[0] == op,
            "unexpected effects or discarded storage result")
    out = fn["signature"]["output"]["Untagged"]
    if op == "get":
        require(scope.typename(out["Adt"]["id"]) == "core::option::Option" and
                out["Adt"]["generics"]["types"] == [returned[1]], "different storage get result")
    elif op == "has":
        require(out == {"Scalar": "Bool"}, "expected boolean storage result")
    else:
        require(out["Adt"]["builtin"] == "Tuple" and not out["Adt"]["generics"]["types"],
                "expected unit removal result")
    writes = []
    if op == "remove":
        writes.append(dict(scope.calls[-1], operation=op, durability=scope.durability, key=scope.key,
                           value=("remove", None)))
    model = dict(format="srbl-storage-operation-v1", endpoint=scope.method(fn), declaration=fn["def_id"],
                 calls=scope.calls, writes=writes, operation=op, durability=scope.durability, key=scope.key,
                 value_type=scope.value, status="projection")
    return dict(model, source=render(model))


def render(model):
    key, variant = model["key"]
    ty = "T_" + identifier(key.split("::", 1)[1])
    value = model["value_type"]
    vc = "ValCodec." + _SCALARS[value] if value in _SCALARS else "T_" + identifier(value) + ".codec"
    op, durability = model["operation"], model["durability"]
    require(op in ("has", "get", "remove") and durability in _DURABILITY, "invalid storage action")
    return f"""import CodecProof
import SorobanLean.SDK.TypedStorageLaws
import SorobanLean.SDK.WriteSequence
namespace RecordProof.Ledger
open SorobanLean.Host SorobanLean.Host.LedgerState SorobanLean.SDK.TypedStorage
open SorobanLean.SDK.StorageCodecs SrblTypes

def target (ctx : Context) : Cell {ty} (Domain {vc}) :=
  ⟨ctx, .{durability}, {ty}.codec.toKeyCodec, {vc}, .v_{identifier(variant)}⟩

def operation (ctx : Context) := (target ctx).{op}
end RecordProof.Ledger
"""


def plan(model, schema, codecs):
    name = model["endpoint"].split("::")[-1]
    op, ty = model["operation"], model["value_type"]
    expected = {"get": [{"kind": "Option", "args": [ty]}], "has": ["bool"], "remove": []}[op]
    fns = [fn for fn in schema["functions"] if fn["name"] == name]
    output = codecs["abi_codecs"].get(name + "::output:0")
    require(output and len(fns) == 1 and fns[0]["inputs"] == [] and fns[0]["outputs"] == expected,
            "different storage operation ABI")
    laws = """
namespace RecordProof.Ledger
open SorobanLean.Host SorobanLean.Host.LedgerState SorobanLean.SDK.TypedStorage
open SorobanLean.SDK.StorageCodecs SrblTypes
"""
    if op == "remove":
        names = ["remove_committed", "remove_frame", "remove_rollback"]
        laws += """
theorem remove_committed (ctx : Context) (s t : State)
    (ok : runTx (operation ctx) s = (.ok (), t)) :
    (target ctx).read t = .ok none ∧
    t = {s with store := Storage.updateSlot s.store (target ctx).slot none} :=
  ⟨(target ctx).remove_readback (commit_run ok),
    ((target ctx).remove_exact.mp (commit_run ok)).2.2.symm⟩

theorem remove_frame (ctx : Context) (s t : State) (other : Cell K V)
    (different : other.slot ≠ (target ctx).slot)
    (ok : runTx (operation ctx) s = (.ok (), t)) :
    other.read t = other.read s :=
  (target ctx).remove_frame other different (commit_run ok)

theorem remove_rollback (ctx : Context) (s t : State) (e : HostError)
    (bad : runTx (operation ctx) s = (.error e, t)) :
    t.store = s.store ∧ t.contractTtl = s.contractTtl :=
  failed_storage bad
"""
    else:
        names = [op + "_exact", op + "_denied"]
        result = ("(Storage.valueAt s.store (target ctx).slot).isSome" if op == "has"
                  else "(Storage.valueAt s.store (target ctx).slot)")
        access = "Storage.enforce ctx.storage (target ctx).slot .readOnly"
        if op == "has":
            laws += f"""
theorem has_exact (ctx : Context) (s : State)
    (access : {access} = .ok ()) :
    (operation ctx).run s = (.ok {result}, s) := by
  rw [operation, Cell.has_run, Cell.present_spec]
  change Storage.enforce (target ctx).ctx.storage _ _ = _ at access
  rw [access]
  rfl
"""
        else:
            laws += f"""
theorem get_exact (ctx : Context) (s : State)
    (access : {access} = .ok ()) :
    (operation ctx).run s =
      ((match {result} with
        | none => .ok none
        | some raw => ((target ctx).vc.decode raw).map some), s) := by
  rw [operation, Cell.get_run, Cell.read_spec]
  change Storage.enforce (target ctx).ctx.storage _ _ = _ at access
  rw [access]
  cases Storage.valueAt s.store (target ctx).slot <;> rfl
"""
        laws += f"""
theorem {op}_denied (ctx : Context) (s : State) (e : Storage.Error)
    (access : {access} = .error e) :
    (operation ctx).run s = (.error (HostError.ofStorageError e), s) := by
  rw [operation, Cell.{op}_run, Cell.{'present' if op == 'has' else 'read'}_spec]
  change Storage.enforce (target ctx).ctx.storage _ _ = _ at access
  rw [access]
  {'rfl' if op == 'has' else ''}
"""
    names.append(op + "_return")
    laws += f"""
def exportResult (ctx : Context) (s : State) (f : GuestAbi.Frame) : Except HostError (Value.Word × GuestAbi.Frame) :=
  match (runTx (operation ctx) s).1 with
  | .error e => .error e
  | .ok v => GuestAbi.encode f ({output}.encode v)

theorem {op}_return (ctx : Context) (s t : State) (v : Domain {output})
    (ok : runTx (operation ctx) s = (.ok v, t))
    (f g : GuestAbi.Frame) (w : Value.Word)
    (out : GuestAbi.encode f ({output}.encode v) = .ok (w, g)) :
    exportResult ctx s f = .ok (w, g) ∧ {output}.fromGuest g w = .ok v ∧ GuestAbi.Extends f g := by
  refine ⟨?_, {output}.guest_roundtrip v out⟩
  simp only [exportResult, ok, out]
"""
    return render(model), names, laws, ("Restored ledger, enforced footprint, modeled operation and guest export. "
                                       "Instance effects precede dirty-map flush. Production traps and metering remain open.")
