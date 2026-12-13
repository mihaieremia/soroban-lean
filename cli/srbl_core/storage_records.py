"""Generate typed registry theorems over concrete ABI and storage-key codecs.

Recognize two complementary extracted operations independently, with named
zero-payload enum keys. No endpoint, key or record names are fixed. The
interpreted method is embedded verbatim and cannot select a different key,
value, endpoint or result without changing its Lean statement.
"""
import re

from . import codec_generator
from .execution import require
from .lean import theorem_commands
from .storage_binding import NAME, _definition, _dictionaries

_DECLS = """
namespace RecordBinding
open SorobanLean.Host SorobanLean.Host.LedgerState
open SorobanLean.SDK.Invocation SorobanLean.SDK.StorageCodecs SorobanLean.SDK.TypedStorage
abbrev Result := Action
abbrev soroban_sdk.address.Address := StellarAsset.Address
abbrev soroban_sdk.env.Env := Context
def soroban_sdk.env.Env.storage (ctx : Context) : Action Context := pure ctx
def soroban_sdk.storage.Storage.persistent (ctx : Context) : Action Context := pure ctx
abbrev @ROW@ := SrblTypes.T_@ROW@
abbrev @KEY@ := SrblTypes.T_@KEY@
abbrev @KEY@.@BOOK@ := SrblTypes.T_@KEY@.v_@BOOK@
abbrev Book := OrderedMap ValCodec.address @ROW@
def book (ctx : Context) (key : @KEY@) : Cell @KEY@ Book :=
  ⟨ctx, .persistent, SrblTypes.T_@KEY@.codec.toKeyCodec,
    ValCodec.sdkMap ValCodec.address SrblTypes.T_@ROW@.codec, key⟩
"""

_INIT = """
abbrev i128 := 128
abbrev @KEY@.@TOTAL@ := SrblTypes.T_@KEY@.v_@TOTAL@
def supply (ctx : Context) (key : @KEY@) : Cell @KEY@ (BitVec 128) :=
  ⟨ctx, .persistent, SrblTypes.T_@KEY@.codec.toKeyCodec, ValCodec.i128Bits, key⟩
def emptyBook : Book := ⟨[], by simp [OrderedMap.Valid]⟩
def soroban_sdk.map.Map.new (_ _ _ _ : Unit) (_ : Context) : Action Book := pure emptyBook
class Stored (α : Type) where
  cell : Context → @KEY@ → Cell @KEY@ α
instance : Stored Book := ⟨book⟩
instance : Stored (BitVec 128) := ⟨supply⟩
def soroban_sdk.storage.Persistent.set {α : Type} [Stored α] (_ _ : Unit)
    (ctx : Context) (key : @KEY@) (v : α) : Action Unit :=
  (Stored.cell ctx key).set v
"""

_INIT_LAWS = """
theorem transition (ctx : Context) :
    @ROOT@ ctx = (do
      (book ctx @KEY@.@BOOK@).set emptyBook
      (supply ctx @KEY@.@TOTAL@).set 0) := by rfl

theorem distinct (ctx : Context) :
    (book ctx @KEY@.@BOOK@).slot ≠ (supply ctx @KEY@.@TOTAL@).slot := by
  intro h
  have eq : SrblTypes.T_@KEY@.codec.encode @KEY@.@BOOK@ =
            SrblTypes.T_@KEY@.codec.encode @KEY@.@TOTAL@ := congrArg Storage.Slot.key h
  cases SrblTypes.T_@KEY@.codec.injective eq

theorem effect (ctx : Context) (s t : State)
    (h : (@ROOT@ ctx).run s = (.ok (), t)) :
    (book ctx @KEY@.@BOOK@).read t = .ok (some emptyBook) ∧
    (supply ctx @KEY@.@TOTAL@).read t = .ok (some 0) ∧
    ∀ {K V : Type} (other : Cell K V), other.slot ≠ (book ctx @KEY@.@BOOK@).slot →
      other.slot ≠ (supply ctx @KEY@.@TOTAL@).slot → other.read t = other.read s := by
  rw [transition, Cell.bind_run] at h
  cases h1 : ((book ctx @KEY@.@BOOK@).set emptyBook).run s with
  | mk outcome mid =>
    rw [h1] at h
    cases outcome with
    | error err => cases h
    | ok u =>
      cases u
      have h2 : ((supply ctx @KEY@.@TOTAL@).set 0).run mid = (.ok (), t) := h
      exact ⟨((supply ctx @KEY@.@TOTAL@).set_frame _ (distinct ctx) h2).trans
          ((book ctx @KEY@.@BOOK@).set_readback h1),
        (supply ctx @KEY@.@TOTAL@).set_readback h2,
        fun other ne1 ne2 => ((supply ctx @KEY@.@TOTAL@).set_frame other ne2 h2).trans
          ((book ctx @KEY@.@BOOK@).set_frame other ne1 h1)⟩

theorem rollback (ctx : Context) (s t : State) (err : HostError)
    (fail : runTx (@ROOT@ ctx) s = (.error err, t)) :
    t.store = s.store ∧ t.contractTtl = s.contractTtl :=
  failed_storage fail
"""

_READ = """
def soroban_sdk.storage.Persistent.get (_ _ _ : Unit) (ctx : Context) (key : @KEY@) :
    Action (Option Book) := (book ctx key).get

inductive core.ops.control_flow.ControlFlow where
  | Continue (xs : Book)
  | Break (u : Unit)

def core.option.Option.Insts.CoreOpsTry_traitTry.branch (x : Option Book) :
    Action core.ops.control_flow.ControlFlow :=
  pure (match x with | some xs => .Continue xs | none => .Break ())

def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
    (α : Type) (_ : Unit) : Action (Option α) := pure none

def soroban_sdk.map.Map.get (_ _ _ _ : Unit) (xs : Book) (k : StellarAsset.Address) :
    Action (Option @ROW@) :=
  pure (xs.val.lookup k)
"""

_READ_LAWS = """
theorem map_lookup (xs : Book) (k : StellarAsset.Address) :
    SorobanLean.SDK.Map.get SorobanLean.SDK.StoredMap.cmp SrblTypes.T_@ROW@.codec.decode
      (OrderedMap.entries ValCodec.address SrblTypes.T_@ROW@.codec xs)
      (ValCodec.address.encode k) = .ok (xs.val.lookup k) :=
  (OrderedMap.represents ValCodec.address SrblTypes.T_@ROW@.codec xs).2 k

theorem lookup (ctx : Context) (k : StellarAsset.Address) (s : State) :
    (@ROOT@ ctx k).run s =
      (((book ctx @KEY@.@BOOK@).read s).map
        (fun m => m.bind (fun xs => xs.val.lookup k)), s) := by
  change (((book ctx @KEY@.@BOOK@).get >>= fun m => do
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch m
    match cf with
    | .Continue xs => pure (xs.val.lookup k)
    | .Break _ => pure none : Action (Option @ROW@)).run s) = _
  rw [Cell.bind_run, Cell.get_run]
  cases h : (book ctx @KEY@.@BOOK@).read s with
  | error err => rfl
  | ok m => cases m <;> rfl

theorem rollback (ctx : Context) (k : StellarAsset.Address) (s t : State) (err : HostError)
    (fail : runTx (@ROOT@ ctx k) s = (.error err, t)) :
    t.store = s.store ∧ t.contractTtl = s.contractTtl :=
  failed_storage fail
"""


def _shape(name, definition, abi):
    src = " ".join(definition.split())
    prefix = rf"def {re.escape(name)} \((?P<env>{NAME}) : soroban_sdk\.env\.Env\)"
    store = (rf"let (?P<s>{NAME}) ← soroban_sdk\.env\.Env\.storage (?P=env) "
             rf"let (?P<p>{NAME}) ← soroban_sdk\.storage\.Storage\.persistent (?P=s) ")
    slot = rf"(?P=p) (?P<key>{NAME})\.(?P<book>{NAME})"
    init = (prefix + rf" : Result Unit := do let (?P<xs>{NAME}) ← "
            r"soroban_sdk\.map\.Map\.new (?P<new>.+?) (?P=env) " + store +
            r"soroban_sdk\.storage\.Persistent\.set (?P<put>.+?) " + slot +
            r" (?P=xs) soroban_sdk\.storage\.Persistent\.set (?P<totalput>.+?) "
            rf"(?P=p) (?P=key)\.(?P<total>{NAME}) 0#i128")
    read = (prefix + rf" \((?P<owner>{NAME}) : soroban_sdk\.address\.Address\) : "
            rf"Result \(Option (?P<row>{NAME})\) := do " + store +
            rf"let (?P<o>{NAME}) ← soroban_sdk\.storage\.Persistent\.get (?P<get>.+?) " + slot +
            rf" let (?P<cf>{NAME}) ← core\.option\.Option\.Insts\.CoreOpsTry_traitTry\.branch (?P=o) "
            rf"match (?P=cf) with \| core\.ops\.control_flow\.ControlFlow\.Continue (?P<xs>{NAME}) => "
            r"soroban_sdk\.map\.Map\.get (?P<lookup>.+?) (?P=xs) (?P=owner) "
            rf"\| core\.ops\.control_flow\.ControlFlow\.Break (?P<residual>{NAME}) => "
            r"core\.option\.Option\.Insts\.CoreOpsTry_traitFromResidualOptionNever\.from_residual "
            r"(?P=row) (?P=residual)")
    write = not abi["inputs"] and not abi["outputs"]
    match = re.fullmatch(init if write else read, src)
    require(match, "expected direct storage access, empty map and total initialization, or optional map lookup")
    fields = match.groupdict()
    arities = {}
    counts = dict(new=4, put=2, totalput=2) if write else dict(get=3, lookup=4)
    for field, expected in counts.items():
        count, symbols = _dictionaries(fields[field])
        require(count == expected, "wrong registry conversion argument count")
        for sym, n in symbols.items():
            require(arities.setdefault(sym, n) == n, "registry conversion arity mismatch")
    rows = {m[1] for symbol in arities if (m := re.fullmatch(
        rf"({NAME})\.Insts\.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever", symbol))}
    require(len(rows) == 1, "need one record conversion")
    row, = rows
    if write:
        require(fields["book"] != fields["total"], "initialization requires distinct keys")
    else:
        require(fields["row"] == row and abi["outputs"] == [
            {"option": {"value_type": {"udt": {"name": row}}}}] and
            [(arg["name"], arg["type"]) for arg in abi["inputs"]] == [(fields["owner"], "address")],
            "record read and ABI disagree")
    return dict(write=write, key=fields["key"], book=fields["book"], row=row,
                total=fields.get("total"), dictionaries=arities, durability="persistent")


def generate(text, root, abi, schema):
    name, definition = _definition(text, root)
    binding = _shape(name, definition, abi)
    plan = codec_generator.plan(dict(schema, functions=[]))
    require(not plan["diagnostics"], "registry codecs unavailable: " + "; ".join(plan["diagnostics"]))
    key, row = binding["key"], binding["row"]
    require(key in plan["codecs"] and row in plan["codecs"], "missing record or key codec")
    key_decl, = [decl for decl in schema["types"] if decl["name"] == key]
    keys = [binding["book"]] + ([binding["total"]] if binding["write"] else [])
    require(key_decl["kind"] == "enum" and set(keys) <= {
        v["name"] for v in key_decl["variants"] if not v["args"]}, "missing key variant")
    prelude = _DECLS + (_INIT if binding["write"] else _READ)
    dictionaries = [f"def {symbol}" + " (_ : Unit)" * n + " := ()"
                    for symbol, n in sorted(binding["dictionaries"].items())]
    laws = _INIT_LAWS if binding["write"] else _READ_LAWS
    names = ["transition", "distinct", "effect", "rollback"] if binding["write"] else [
        "map_lookup", "lookup", "rollback"]
    names = ["RecordBinding." + n for n in names]
    model = "\n".join([prelude, *dictionaries, definition, laws, "end RecordBinding"])
    for token, value in dict(ROOT=name, KEY=key, ROW=row, BOOK=binding["book"],
                             TOTAL=binding["total"]).items():
        if value:
            model = model.replace("@" + token + "@", value)
    code = "\n".join(["import SorobanLean.SDK.CollectionProjection",
                      "import SorobanLean.SDK.TypedStorageLaws", plan["source"],
                      model, theorem_commands(names, True), "#assert_module_standard_axioms", ""])
    binding.update(codecs=plan["codecs"], assumptions=plan["assumptions"])
    return code, plan["theorems"] + names, binding
