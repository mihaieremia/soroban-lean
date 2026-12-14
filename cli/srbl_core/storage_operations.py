"""Direct SDK storage calls with checked return flow and concrete key codecs."""
from . import record_values
from .codec_generator import _SCALARS
from .storage_transition import Initializer, UnsupportedTransition, identifier, require

_DURABILITY = ("persistent", "temporary", "instance")
_CALLS = {f"soroban_sdk::storage::{d.title()}::{op}": (d, op)
          for d in _DURABILITY for op in ("has", "get", "remove", "set")}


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

    def rhs(self, expr, local):
        if "BinaryOp" in expr and getattr(self, "scalar_cast", False):
            return record_values.binary(self, expr["BinaryOp"], local)
        if "UnaryOp" in expr:
            if "Cast" in expr["UnaryOp"][0]:
                self.scalar_cast = True
            return record_values.cast(self, expr["UnaryOp"], local)
        if "Use" in expr:
            operand = expr["Use"][0]
            if "Move" in operand or "Copy" in operand:
                place = operand["Move"] if "Move" in operand else operand["Copy"][0]
                value = local[place["kind"]["Local"]]
                if value[0] == "computed":
                    require(self.value_type(place["ty"]) == "i128", "different arithmetic destination")
                    return value
                require(value[0] == "input" and self.inputs[value[1]] == place["ty"], "invalid key input")
                return value
        if "Aggregate" in expr and expr["Aggregate"][1]:
            agg, fields = expr["Aggregate"]
            ty, tag, field = agg["Adt"]
            if field is None and tag is None and ty["builtin"] is None:
                return record_values.aggregate(self, ty, fields, local)
            require(field is None and type(tag) is int and tag >= 0 and not hasattr(self, "slots"),
                    "expected one enum key")
            variant = self.decl("type", ty["id"])["kind"]["Enum"][tag]
            require(variant["id"] == tag and len(variant["fields"]) == len(fields), "different key arity")
            self.slots = []
            for decl, operand in zip(variant["fields"], fields):
                require(decl["is_positional"] and operand["Move"]["ty"] == decl["ty"], "different key field")
                _, index = self.rhs({"Use": [operand, "Yes"]}, local)
                self.slots.append(index)
            self.constructed = self.ty({"Untagged": {"Adt": ty}}), identifier(variant["name"])
            return self.constructed
        return super().rhs(expr, local)

    def call(self, item, local, stmt):
        target = item["call"]["func"]["Regular"]
        fid = target["kind"]["Fun"]
        fn = self.decl("fun", fid)
        if fn["item_meta"]["is_local"]:
            return super().call(item, local, stmt)
        name = self.method(fn)
        if name not in _CALLS or (not self.inputs and _CALLS[name][1] == "set"):
            return super().call(item, local, stmt)
        require(not self.operation and len(self.frames) == 1, "expected one direct storage operation")
        if self.inputs and not hasattr(self, "slots"):
            raise UnsupportedTransition("not an argument-built key")
        self.durability, self.operation = _CALLS[name]
        unwind = item["on_unwind"]["statements"]
        require(unwind[-1]["kind"] == "UnwindResume" and all("StorageDead" in s["kind"] for s in unwind[:-1]),
                "effectful storage unwind")
        receiver, self.key, *extra = [local[a["Move"]["kind"]["Local"]] for a in item["call"]["args"]]
        types = target["generics"]["types"]
        require(receiver == ("store", self.durability) and self.ty(types[0]) == self.key[0],
                "different storage receiver or key")
        require(self.key[0].startswith(self.data["crate_name"] + "::"), "expected local enum key")
        site = dict(callee=name, declaration=fid, statement=stmt["id"], span=stmt["span"]["Untagged"]["data"])
        self.calls.append(site)
        self.value = "()"
        if self.operation == "set":
            require(len(extra) == 1 and len(types) == 4 and types[2:] == [{"Untagged": "Never"}] * 2,
                    "different stored value or conversion")
            kind, payload = extra[0]
            if kind == "record":
                record, self.record_fields = payload
                require(record == types[1], "different stored record")
            else:
                require(kind == "input" and types[1] == self.inputs[payload], "different stored input")
                self.value_slot = payload
            self.value = self.value_type(types[1])
            return ("set", None)
        require(not extra, "extra storage arguments")
        if self.operation == "get":
            require(len(types) == 5 and types[2] == types[4] == {"Untagged": "Never"} and self.ty(types[3]) in
                    ("soroban_env_common::error::Error", "soroban_env_common::val::ConversionError"),
                    "unsupported storage conversion")
            self.value = self.value_type(types[1])
            return ("get", types[1])
        require(len(types) == 2 and types[1] == {"Untagged": "Never"}, "unsupported key conversion")
        return (self.operation, None)


def project(doc, fn):
    scope = Operation(doc)
    scope.computations = []
    try:
        env, *scope.inputs = fn["signature"]["inputs"]
        if scope.inputs:
            if scope.ty(env) != "soroban_sdk::env::Env":
                return None
            scope.frames = [fn["def_id"]]
            args = [("env", None), *(("input", i) for i in range(len(scope.inputs)))]
            returned = scope.run(fn, arguments=args)
        else:
            returned = scope.run(fn)
    except (KeyError, TypeError, IndexError, AttributeError, ValueError) as exc:
        if not scope.operation and not hasattr(scope, "slots") and not getattr(scope, "scalar_cast", False):
            return None  # Other projectors handle map operations and initializers.
        raise UnsupportedTransition(f"unresolved storage operation: {exc}") from exc
    if not scope.operation:
        return None
    if scope.inputs and not hasattr(scope, "slots"):
        return None
    for computation in scope.computations:
        require(any(f.get("operands") is computation["operands"] for f in getattr(scope, "record_fields", [])),
                "discarded arithmetic result")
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
                "expected unit storage result")
    writes = []
    if op == "set":
        writes.append(dict(scope.calls[-1], operation=op, durability=scope.durability, key=scope.key,
                           value=("record", scope.record_fields) if hasattr(scope, "record_fields")
                           else ("input", scope.value_slot)))
    if op == "remove":
        writes.append(dict(scope.calls[-1], operation=op, durability=scope.durability, key=scope.key,
                           value=("remove", None)))
    model = dict(format="srbl-storage-operation-v1", endpoint=scope.method(fn), declaration=fn["def_id"],
                 calls=scope.calls, writes=writes, operation=op, durability=scope.durability, key=scope.key,
                 value_type=scope.value, status="projection")
    if scope.inputs:
        require(scope.key is scope.constructed, "unused argument-built key")
        used = set(scope.slots)
        if hasattr(scope, "record_fields"):
            model["record_fields"] = scope.record_fields
            used.update(v["index"] for f in scope.record_fields for v in f.get("operands", []))
            used.update(f["index"] for f in scope.record_fields if "index" in f)
        elif op == "set":
            model["value_slot"] = scope.value_slot
            used.add(scope.value_slot)
        require(used == set(range(len(scope.inputs))), "unused key inputs")
        model.update(inputs=[scope.value_type(t) for t in scope.inputs], slots=scope.slots)
    return dict(model, source=render(model))


def parameters(model, prefix="a"):
    params, args = [], []
    for i, t in enumerate(model.get("inputs", [])):
        codec = "ValCodec." + _SCALARS[t] if t in _SCALARS else "T_" + identifier(t) + ".codec"
        params.append(f" ({prefix}{i} : Domain {codec})")
        args.append(f" {prefix}{i}")
    return "".join(params), "".join(args)


def checked_fields(model):
    return [(j, f) for j, f in enumerate(model.get("record_fields", [])) if "binary" in f]


def arithmetic_laws(model):
    params, _ = parameters(model)
    proofs = []
    for j, field in checked_fields(model):
        z = record_values.integer_term(field, "a")
        value = record_values.render(model) + ".f_" + identifier(field["name"])
        bounds = [f"  have bound{i} := a{i}.toNat_lt" for i, t in enumerate(model["inputs"])
                  if t in ("u32", "u64")]
        proofs.append(f"""
theorem arithmetic_exact_{j}{params} :
    SorobanLean.SDK.RecordBounds.checkedI128 {z} = some {value} ∧
    {value}.toInt = {z} := by
{chr(10).join(bounds)}
{record_values.arithmetic_bounds(field, "a", j)}
  exact SorobanLean.SDK.RecordBounds.checked_exact {z} (by omega)
""")
    return "".join(proofs)


def render(model):
    key, variant = model["key"]
    ty = "T_" + identifier(key.split("::", 1)[1])
    value = model["value_type"]
    vc = "ValCodec." + _SCALARS[value] if value in _SCALARS else "T_" + identifier(value) + ".codec"
    op, durability = model["operation"], model["durability"]
    require(op in ("has", "get", "remove", "set") and durability in _DURABILITY, "invalid storage action")
    params, args = parameters(model)
    value_arg = " " + record_values.render(model) if op == "set" else ""
    fields = "".join(f" a{i}" for i in model.get("slots", []))
    return f"""import CodecProof
import SorobanLean.SDK.TypedStorageLaws
import SorobanLean.SDK.WriteSequence
namespace RecordProof.Ledger
open SorobanLean.Host SorobanLean.Host.LedgerState SorobanLean.SDK.TypedStorage
open SorobanLean.SDK.StorageCodecs SrblTypes

def target (ctx : Context){params} : Cell {ty} (Domain {vc}) :=
  ⟨ctx, .{durability}, {ty}.codec.toKeyCodec, {vc}, .v_{identifier(variant)}{fields}⟩

def operation (ctx : Context){params} := (target ctx{args}).{op}{value_arg}
{arithmetic_laws(model)}end RecordProof.Ledger
"""


def plan(model, schema, codecs):
    name = model["endpoint"].split("::")[-1]
    op, ty = model["operation"], model["value_type"]
    expected = {"get": [{"kind": "Option", "args": [ty]}], "has": ["bool"], "remove": [], "set": []}[op]
    fns = [fn for fn in schema["functions"] if fn["name"] == name]
    output = codecs["abi_codecs"].get(name + "::output:0")
    require(output and len(fns) == 1 and [a["type"] for a in fns[0]["inputs"]] == model.get("inputs", []) and fns[0]["outputs"] == expected,
            "different storage operation ABI")
    if "record_fields" in model:
        records = [t for t in schema["types"] if t["name"] == ty and t["kind"] == "struct"]
        require(len(records) == 1 and sorted((f["name"], f["type"]) for f in model["record_fields"]) ==
                sorted((f["name"], f["type"]) for f in records[0]["fields"]), "different ABI record fields")
    laws = """
namespace RecordProof.Ledger
open SorobanLean.Host SorobanLean.Host.LedgerState SorobanLean.SDK.TypedStorage
open SorobanLean.SDK.StorageCodecs SrblTypes
"""
    if op == "set":
        names = ["set_committed", "set_frame", "set_rollback"]
        value = record_values.render(model)
        laws += f"""
theorem set_committed (ctx : Context) (s t : State)
    (ok : runTx (operation ctx) s = (.ok (), t)) :
    (target ctx).read t = .ok (some {value}) ∧
    t = (target ctx).written s {value} :=
  ⟨(target ctx).set_readback (commit_run ok),
    ((target ctx).set_exact.mp (commit_run ok)).2.2.symm⟩

theorem set_frame (ctx : Context) (s t : State) (other : Cell K V)
    (different : other.slot ≠ (target ctx).slot)
    (ok : runTx (operation ctx) s = (.ok (), t)) :
    other.read t = other.read s :=
  (target ctx).set_frame other different (commit_run ok)

theorem set_rollback (ctx : Context) (s t : State) (e : HostError)
    (bad : runTx (operation ctx) s = (.error e, t)) :
    t.store = s.store ∧ t.contractTtl = s.contractTtl :=
  failed_storage bad
"""
    elif op == "remove":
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
    if model.get("inputs"):
        params, args = parameters(model)
        laws = laws.replace("(ctx : Context)", "(ctx : Context)" + params)
        for symbol in ("operation", "target", "exportResult"):
            laws = laws.replace(symbol + " ctx", symbol + " ctx" + args)
        words = " ".join(f"w{i}" for i in range(len(model["inputs"])))
        cases, admitted = [], []
        for i in range(len(model["inputs"])):
            codec = codecs["abi_codecs"][f"{name}::input:{i}"]
            decode = f"{codec}.fromGuest f w{i}"
            pad = "  " * (1 + i)
            cases.extend([pad + "match " + decode + " with", pad + "| .error e => (Except.error e, s)",
                          pad + f"| .ok a{i} =>"])
            admitted.append(f"(h{i} : {decode} = .ok a{i})")
        names.extend(["key_admitted", "key_rejected"])
        laws += f"""
def invokeKey (ctx : Context) (s : State) (f : GuestAbi.Frame) ({words} : Value.Word) :=
{chr(10).join(cases)}
{pad}  runTx (operation ctx{args}) s

theorem key_admitted (ctx : Context){params} (s : State) (f : GuestAbi.Frame) ({words} : Value.Word)
    {' '.join(admitted)} :
    invokeKey ctx s f {words} = runTx (operation ctx{args}) s := by
  simp only [invokeKey, {', '.join('h'+str(i) for i in range(len(admitted)))}]

theorem key_rejected (ctx : Context) (s t : State) (f : GuestAbi.Frame) ({words} : Value.Word)
    (e : HostError) (bad : invokeKey ctx s f {words} = (.error e, t)) :
    t.store = s.store ∧ t.contractTtl = s.contractTtl := by
  unfold invokeKey at bad
  repeat' first | split at bad | exact failed_storage bad | cases bad <;> exact ⟨rfl, rfl⟩
"""
    names.extend(f"arithmetic_exact_{j}" for j, _ in checked_fields(model))
    return render(model), names, laws, ("Restored ledger, enforced footprint, modeled operation and guest export. "
                                       "Instance effects precede dirty-map flush. Production traps and metering remain open.")
