"""Recognize a typed storage.get(&key)?.get(owner) body in structured LLBC."""
from .storage_transition import Initializer, UnsupportedTransition, identifier, path, require


class Read(Initializer):
    def named(self, fn):
        parts = fn["item_meta"]["name"]
        if "Trait" not in parts[-2].get("Impl", {}):
            return self.method(fn)
        trait = self.data["trait_impls"][parts[-2]["Impl"]["Trait"]]["impl_trait"]
        ty = trait["generics"]["types"][0]["Untagged"]["Adt"]
        require(self.typename(ty["id"]) == "core::option::Option", "unexpected Try receiver")
        return path(self.data["trait_decls"][trait["id"]]["item_meta"]["name"]) + "::" + path(parts[-1:])

    def check_argument(self, ty, value):
        if not isinstance(value, str):
            return super().check_argument(ty, value)
        raw = ty["Untagged"]
        if "Ref" in raw:
            _, ty, mode = raw["Ref"]
            require(mode == "Shared", "mutable read reference")
            raw = ty["Untagged"]
        map_ty = ("map", self.owner, self.record)
        if value in ("lookup", "optional"):
            adt = raw["Adt"]
            require(self.typename(adt["id"]) == "core::option::Option", "expected optional helper value")
            ty, = adt["generics"]["types"]
        expected = {"owner": self.owner, "lookup": self.record, "map": map_ty, "optional": map_ty}
        require(value in expected and self.ty(ty) == expected[value], "read helper type mismatch")

    def run(self, fn, const=False, arguments=None):
        if const:
            return super().run(fn, const=True)
        body = fn["body"]["Structured"]
        require(arguments is not None and body["locals"]["arg_count"] == len(arguments), "read helper arity")
        prior = self.matched
        result = self.block(body["body"]["statements"], dict(enumerate(arguments, 1)))
        require(prior == self.matched or result == "lookup", "unsupported helper early return")
        return result

    def block(self, ops, local, residual=False):
        self.remaining -= len(ops)
        require(self.remaining >= 0, "read expansion limit reached")
        for i, stmt in enumerate(ops):
            op = stmt["kind"]
            if op == "Return":
                require(i == len(ops) - 1, "early return")
                return local[0]
            require(isinstance(op, dict) and len(op) == 1, "unsupported read control flow")
            if "StorageLive" in op or "StorageDead" in op:
                local.pop(next(iter(op.values())), None)
            elif "Borrowck" in op and "FakeRead" in op["Borrowck"]:
                continue
            elif "Assign" in op:
                dst, expr = op["Assign"]
                arg = expr.get("Use", [None])[0]
                if arg and ("Move" in arg or "Copy" in arg):
                    place = (arg["Move"] if "Move" in arg else arg["Copy"][0])["kind"]
                    if "Projection" in place:
                        base, field = place["Projection"]
                        require(local[base["kind"]["Local"]] == "flow" and self.matched and
                                field == {"Field": [int(residual), 0]}, "wrong ControlFlow payload")
                        val = "residual" if residual else "map"
                    else:
                        val = local[place["Local"]]
                else:
                    val = self.rhs(expr, local)
                local[dst["kind"]["Local"]] = val
            elif "Switch" in op:
                switch = op["Switch"]
                data = switch["data"]
                place = data["scrutinee"]["Discriminant"]
                ty = place["ty"]["Untagged"]["Adt"]["id"]
                require(not self.matched and local[place["kind"]["Local"]] == "flow" and
                        self.typename(ty) == "core::ops::control_flow::ControlFlow" and
                        data["fallback"] is None and len(data["branches"]) == 2, "wrong Option switch")
                for tag, (disc, dest) in enumerate(data["branches"]):
                    adt, variant = disc["Untagged"][0]["Discriminant"]
                    require(adt["id"] == ty and tag == variant == dest, "changed Option branch")
                normal, absent = switch["branches"]
                require(not normal["statements"], "unexpected success branch")
                self.matched = True
                require(self.block(absent["statements"], local.copy(), True) == "none", "wrong missing return")
            elif "Call" in op:
                c = op["Call"]
                target = c["call"]["func"]["Regular"]
                fid = target["kind"]["Fun"]
                fn = self.decl("fun", fid)
                args = [local[a["Move"]["kind"]["Local"]] for a in c["call"]["args"]]
                cleanup = c["on_unwind"]["statements"]
                require(cleanup[-1]["kind"] == "UnwindResume" and all(
                    "StorageDead" in x["kind"] for x in cleanup[:-1]), "effectful unwind")
                if fn["item_meta"]["is_local"]:
                    require(not residual, "unsupported residual helper")
                    local[c["dest"]["kind"]["Local"]] = self.helper(fn, target, args, stmt)
                    continue
                name = self.named(fn)
                types = target["generics"]["types"]
                if name == "soroban_sdk::storage::Persistent::get" and args[0] == ("store", "persistent"):
                    _, self.key = args
                    self.map_type = self.ty(types[1])
                    require(self.ty(types[0]) == self.key[0] and self.map_type == ("map", self.owner, self.record),
                            "different stored map type")
                    val = "optional"
                elif name == "core::ops::try_trait::Try::branch" and args == ["optional"]:
                    val = "flow"
                elif name == "core::ops::try_trait::FromResidual::from_residual" and args == ["residual"]:
                    val = "none"
                elif name == "soroban_sdk::map::Map::get" and args == ["map", "owner"]:
                    require((self.ty(types[0]), self.ty(types[1])) == (self.owner, self.record), "wrong lookup type")
                    val = "lookup"
                else:
                    local[c["dest"]["kind"]["Local"]] = self.call(c, local, stmt)
                    continue
                self.calls.append(dict(callee=name, declaration=fid, statement=stmt["id"],
                                       span=stmt["span"]["Untagged"]["data"]))
                if len(self.frames) > 1:
                    self.calls[-1]["callers"] = list(self.frames)
                local[c["dest"]["kind"]["Local"]] = val
            else:
                raise UnsupportedTransition(f"unsupported map read statement {stmt['id']}")
        raise UnsupportedTransition("missing read return")

    def extract(self, fn):
        body = fn["body"]["Structured"]
        self.matched = False
        self.frames = [fn["def_id"]]
        env, owner = fn["signature"]["inputs"]
        self.owner = self.ty(owner)
        result = fn["signature"]["output"]["Untagged"]["Adt"]
        require(self.ty(env) == "soroban_sdk::env::Env" and self.owner == "soroban_sdk::address::Address"
                and self.typename(result["id"]) == "core::option::Option", "unsupported map read signature")
        record, = result["generics"]["types"]
        self.record = self.ty(record)
        require(self.block(body["body"]["statements"], {1: ("env", None), 2: "owner"}) == "lookup"
                and sum("definition" not in c for c in self.calls) == 6 and not self.writes and self.matched,
                "unexpected read effects")
        return dict(format="srbl-map-read-v1", endpoint=self.method(fn), declaration=fn["def_id"],
                    calls=self.calls, writes=[], key=self.key, record=self.record, status="projection")


def render(model):
    crate = model["endpoint"].split("::")[0] + "::"
    kt, key = model["key"]
    require(kt.startswith(crate) and model["record"].startswith(crate), "unknown read codec namespace")
    k, r = ("T_" + identifier(t[len(crate):]) for t in (kt, model["record"]))
    return f"""import CodecProof
import SorobanLean.SDK.LazyMapRead
import SorobanLean.SDK.GuestRead

namespace RecordProof.Ledger
open SorobanLean.Host SorobanLean.Host.LedgerState
open SorobanLean.SDK SorobanLean.SDK.TypedStorage SorobanLean.SDK.StorageCodecs SrblTypes

def accounts (ctx : Context) : Cell {k} (OrderedMap ValCodec.address {r}) :=
  ⟨ctx, .persistent, {k}.codec.toKeyCodec, (ValCodec.sdkMap ValCodec.address {r}.codec), .v_{identifier(key)}⟩

def outerAccounts (ctx : Context) : Cell {k} CollectionAbi.Entries :=
  ⟨ctx, .persistent, {k}.codec.toKeyCodec, StoredMap.outer, .v_{identifier(key)}⟩

def lookup (xs : CollectionAbi.Entries) (owner : StellarAsset.Address) :=
  Map.get StoredMap.cmp {r}.codec.decode xs
    (ValCodec.address.encode owner)

def readLedger (ctx : Context) (s : State) (owner : StellarAsset.Address) :
    Except HostError (Map.Result Empty (Option {r})) :=
  match (outerAccounts ctx).read s with
  | .error e => .error e
  | .ok none => .ok (.ok none)
  | .ok (some xs) => .ok (lookup xs owner)

end RecordProof.Ledger
"""


def laws(model, arg_codec, ret_codec):
    record = "T_" + identifier(model["record"].split("::")[-1])
    key_type = "T_" + identifier(model["key"][0].split("::")[-1])
    return f"""
namespace RecordProof.Ledger
open SorobanLean.Host SorobanLean.Host.LedgerState SorobanLean.SDK.StorageCodecs SrblTypes

theorem read_failure (ctx : Context) (s : State) (owner : StellarAsset.Address) (e : HostError)
    (h : (outerAccounts ctx).read s = .error e) :
    readLedger ctx s owner = .error e := by
  simp only [readLedger, h]

theorem read_absent (ctx : Context) (s : State) (owner : StellarAsset.Address)
    (h : (outerAccounts ctx).read s = .ok none) :
    readLedger ctx s owner = .ok (.ok none) := by
  simp only [readLedger, h]

theorem read_present (ctx : Context) (s : State) (owner : StellarAsset.Address)
    (xs : OrderedMap ValCodec.address {record}) (h : (accounts ctx).read s = .ok (some xs)) :
    readLedger ctx s owner = .ok (.ok (xs.val.lookup owner)) := by
  have outer : (outerAccounts ctx).read s = .ok (some (OrderedMap.entries ValCodec.address {record}.codec xs)) :=
    SorobanLean.SDK.TypedStorage.outer_of_typed ctx .persistent (accounts ctx).kc (accounts ctx).key
      ValCodec.address {record}.codec s h
  simp only [readLedger, outer]
  exact congrArg Except.ok ((OrderedMap.represents ValCodec.address {record}.codec xs).2 owner)

theorem read_missing_key (ctx : Context) (s : State) (owner : StellarAsset.Address)
    (xs : CollectionAbi.Entries) (h : (outerAccounts ctx).read s = .ok (some xs))
    (ordered : CollectionAbi.Ordered xs)
    (miss : ∀ raw, (ValCodec.address.encode owner, raw) ∉ xs) :
    readLedger ctx s owner = .ok (.ok none) := by
  simp only [readLedger, h]
  exact congrArg Except.ok (SorobanLean.SDK.Map.get_missing _ _ _ _
    (SorobanLean.SDK.TypedStorage.absent_map_key ordered miss))

theorem read_selected (ctx : Context) (s : State) (owner : StellarAsset.Address)
    (xs : CollectionAbi.Entries) (h : (outerAccounts ctx).read s = .ok (some xs))
    (ordered : CollectionAbi.Ordered xs) (raw : RuntimeVal) (v : {record})
    (member : (ValCodec.address.encode owner, raw) ∈ xs)
    (valid : {record}.codec.decode raw = .ok v) :
    readLedger ctx s owner = .ok (.ok (some v)) := by
  have found := (CollectionAbi.mapGet_iff_mem ordered).mpr member
  simp only [readLedger, h, lookup, SorobanLean.SDK.Map.get,
    SorobanLean.SDK.Map.try_get_present _ _ _ _ _ found, valid]
  rfl

theorem read_invalid (ctx : Context) (s : State) (owner : StellarAsset.Address)
    (xs : CollectionAbi.Entries) (h : (outerAccounts ctx).read s = .ok (some xs))
    (ordered : CollectionAbi.Ordered xs) (raw : RuntimeVal) (e : HostError)
    (member : (ValCodec.address.encode owner, raw) ∈ xs)
    (invalid : {record}.codec.decode raw = .error e) :
    readLedger ctx s owner = .ok (.error .conversionPanic) := by
  have found := (CollectionAbi.mapGet_iff_mem ordered).mpr member
  simp only [readLedger, h]
  exact congrArg Except.ok (SorobanLean.SDK.Map.get_conversion_panics _ _ _ _ _ _ found invalid)

theorem read_after_set (ctx : Context) (s t : State) (owner : StellarAsset.Address)
    (xs : OrderedMap ValCodec.address {record}) (h : ((accounts ctx).set xs).run s = (.ok (), t)) :
    readLedger ctx t owner = .ok (.ok (xs.val.lookup owner)) :=
  read_present ctx t owner xs ((accounts ctx).set_readback h)

open SorobanLean.SDK.GuestRead

def invokeRead (ctx : Context) (s : State) :=
  invoke {arg_codec} {ret_codec} (readLedger ctx s)

theorem abi_return (ctx : Context) (s : State) (f g : GuestAbi.Frame) (arg w : Value.Word) :
    invokeRead ctx s f arg = .returned w g ↔
      ∃ owner v, {arg_codec}.fromGuest f arg = .ok owner ∧
        readLedger ctx s owner = .ok (.ok v) ∧
        GuestAbi.encode f ({ret_codec}.encode v) = .ok (w, g) ∧
        {ret_codec}.fromGuest g w = .ok v ∧ GuestAbi.Extends f g ∧
        ∀ h, GuestAbi.Extends g h → {ret_codec}.fromGuest h w = .ok v :=
  returned_iff _ _ _ _ _ _ _

theorem abi_readback (ctx : Context) (t : State) (owner : StellarAsset.Address)
    (value : Option {record}) (read : readLedger ctx t owner = .ok (.ok value))
    (f : GuestAbi.Frame) (arg : Value.Word) (decoded : {arg_codec}.fromGuest f arg = .ok owner)
    (capacity : value = none ∨ (f.objects.length < 2^31 ∧ f.relative.length < 2^31)) :
    ∃ w g, invokeRead ctx t f arg = .returned w g ∧
      {ret_codec}.fromGuest g w = .ok value := by
  obtain ⟨w, g, enc, ext, later⟩ := ({record}.codec.optionMap_export
    (fun _ => ⟨_, rfl⟩) (by intro x bad; cases bad) f value).mpr capacity
  have back := ({ret_codec}.guest_roundtrip value enc).1
  exact ⟨w, g, (abi_return ctx t f g arg w).mpr
    ⟨owner, _, decoded, read, enc, back, ext, later⟩, back⟩

theorem abi_after_set (ctx : Context) (s t : State) (owner : StellarAsset.Address)
    (xs : OrderedMap ValCodec.address {record}) (h : ((accounts ctx).set xs).run s = (.ok (), t))
    (f : GuestAbi.Frame) (arg : Value.Word) (decoded : {arg_codec}.fromGuest f arg = .ok owner)
    (capacity : xs.val.lookup owner = none ∨ (f.objects.length < 2^31 ∧ f.relative.length < 2^31)) :
    ∃ w g, invokeRead ctx t f arg = .returned w g ∧
      {ret_codec}.fromGuest g w = .ok (xs.val.lookup owner) :=
  abi_readback ctx t owner _ (read_after_set ctx s t owner xs h) f arg decoded capacity

open SorobanLean.SDK

def editCell (ctx : Context) : StoredMap.Cell {key_type} :=
  ⟨ctx, .persistent, (accounts ctx).kc, (accounts ctx).key⟩

def editSchema := OrderedMap.schema ValCodec.address {record}.codec

theorem read_after_edits (ctx : Context) (s t : State) (owner : StellarAsset.Address)
    (xs : OrderedMap ValCodec.address {record}) (initial : (accounts ctx).read s = .ok (some xs))
    (edits : List (StoredMap.Edit StellarAsset.Address {record}))
    (ok : StoredMap.commit editSchema (editCell ctx) s edits = some t) :
    readLedger ctx t owner = .ok (.ok ((edits.foldl StoredMap.update (fun k => xs.val.lookup k)) owner)) := by
  have rep : StoredMap.Stored editSchema (editCell ctx) s (fun k => xs.val.lookup k) :=
    ⟨_, TypedStorage.outer_of_typed ctx .persistent (accounts ctx).kc (accounts ctx).key
      ValCodec.address {record}.codec s initial, OrderedMap.represents ValCodec.address {record}.codec xs⟩
  obtain ⟨entries, load, view⟩ := (StoredMap.commit_sound editSchema (editCell ctx) edits rep ok).1
  change (outerAccounts ctx).read t = .ok (some entries) at load
  simp only [readLedger, load]
  exact congrArg Except.ok (view.2 owner)

theorem abi_repeated_key (ctx : Context) (s t : State) (owner : StellarAsset.Address)
    (xs : OrderedMap ValCodec.address {record}) (initial : (accounts ctx).read s = .ok (some xs))
    (first second : Option {record} → Option {record})
    (ok : StoredMap.commit editSchema (editCell ctx) s [⟨owner, first⟩, ⟨owner, second⟩] = some t)
    (f : GuestAbi.Frame) (arg : Value.Word) (decoded : {arg_codec}.fromGuest f arg = .ok owner)
    (capacity : second (first (xs.val.lookup owner)) = none ∨
      (f.objects.length < 2^31 ∧ f.relative.length < 2^31)) :
    ∃ w g, invokeRead ctx t f arg = .returned w g ∧
      {ret_codec}.fromGuest g w = .ok (second (first (xs.val.lookup owner))) := by
  have read := read_after_edits ctx s t owner xs initial _ ok
  rw [StoredMap.repeated] at read
  exact abi_readback ctx t owner _ read f arg decoded capacity

theorem abi_invalid (ctx : Context) (s : State) (owner : StellarAsset.Address)
    (f : GuestAbi.Frame) (arg : Value.Word) (decoded : {arg_codec}.fromGuest f arg = .ok owner)
    (xs : CollectionAbi.Entries) (h : (outerAccounts ctx).read s = .ok (some xs))
    (ordered : CollectionAbi.Ordered xs) (raw : RuntimeVal) (e : HostError)
    (member : (ValCodec.address.encode owner, raw) ∈ xs)
    (invalid : {record}.codec.decode raw = .error e) :
    invokeRead ctx s f arg = .mapFailure .conversionPanic := by
  simp only [invokeRead, invoke, decoded, read_invalid ctx s owner xs h ordered raw e member invalid]
"""


NAMES = ["read_failure", "read_absent", "read_present", "read_after_set", "read_missing_key", "read_selected", "read_invalid",
         "abi_return", "abi_after_set", "abi_invalid", "abi_readback", "read_after_edits", "abi_repeated_key"]
