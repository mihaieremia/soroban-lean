"""Check direct typed SDK storage transitions under an explicit interpretation.

Aeneas method text is preserved verbatim. Lean checks the transition against
a typed cell, with every external dictionary interpreted *conditionally*.
This is never SDK or extracted Rust implementation correspondence.
"""
import json
from pathlib import Path
import re
import subprocess

from . import diverging_calls
from .evidence import fingerprint
from .execution import CheckError, digest, require, run, write_json
from .lean import statement_hashes, theorem_commands
from .native_extract import native_origin

FORMAT = "srbl-storage-bindings-v1"
ASSUMPTIONS = [
    "Trust the pinned scan, ABI, Charon and Aeneas endpoint linkage.",
    "Interpret the extracted method with the SDK action monad. Conversion dictionaries are erased.",
    "Inputs, keys and codecs faithfully represent admitted SDK values. Storage access can fail.",
    "The invocation context supplies a restored ledger and reconciled executable references.",
    "Instance operations describe tentative frame storage only. Flush and dirty flags are open.",
    "Production SDK, host, gas, object representation and Wasm correspondence are open.",
]
NAME = r"[A-Za-z_][A-Za-z0-9_]*"
OPERATION = re.compile(r"\bsoroban_sdk\.storage\.(Persistent|Temporary|Instance)\.(" + NAME + r")\b")
SCALARS = {
    "address": "soroban_sdk.address.Address",
    "bool": "Bool",
    "u32": "Std.U32",
    "u64": "Std.U64",
    "i32": "Std.I32",
    "i64": "Std.I64",
    "u128": "Std.U128",
    "i128": "Std.I128",
    "symbol": "soroban_sdk.symbol.Symbol",
    "bytes": "soroban_sdk.bytes.Bytes",
    "string": "soroban_sdk.string.String",
}

EXTEND = ("extend_ttl", "extend_ttl_with_limits")
UPDATE = ("update", "try_update")
TRY_TYPE = "(core.result.Result Std.U32 soroban_env_common.error.Error)"


def _callback_name(name, op):
    result = "U32" if op == "update" else "ResultU32Error"
    return name + ".closure.Insts.CoreOpsFunctionFnOnceTupleOptionU32" + result


HEADER = """import SorobanLean.SDK.TypedStorageLaws
import SorobanLean.SDK.ScalarCodec
import SorobanLean.ProofAudit
import SorobanLean.SDK.CollectionCodecs
@CODECS@
namespace StorageBinding
open SorobanLean.Host SorobanLean.Host.LedgerState
open SorobanLean.SDK.Invocation SorobanLean.SDK.StorageCodecs SorobanLean.SDK.TypedStorage
abbrev Result (α : Type) := ReaderT Context Action α
theorem runThen (a : Action α) (f : α → Action β) (s : State) :
    (a >>= f).run s = ExceptT.bindCont f (a.run s).1 (a.run s).2 := by rfl
def ok (x : α) : Result α := pure x
abbrev Std.U32 := UInt32
abbrev Std.U64 := UInt64
abbrev Std.I32 := Int32
abbrev Std.I64 := Int64
abbrev Std.U128 := BitVec 128
abbrev Std.I128 := BitVec 128
abbrev u32 := 32
local instance : Coe (BitVec u32) UInt32 where coe := fun x => ⟨x⟩
abbrev soroban_sdk.address.Address := StellarAsset.Address
abbrev soroban_sdk.symbol.Symbol := SrblTypes.Domain ValCodec.sdkSymbol
abbrev soroban_sdk.bytes.Bytes := SrblTypes.Domain ValCodec.sdkBytes
abbrev soroban_sdk.string.String := SrblTypes.Domain ValCodec.sdkString
class HasCodec (κ : Type) where
  codec : ValCodec κ
abbrev soroban_sdk.map.Map (κ ν : Type) [HasCodec κ] :=
  OrderedMap (HasCodec.codec (κ := κ)) ν
abbrev soroban_sdk.vec.Vec (ν : Type) := List ν
def core.option.Option.unwrap_or (x : Option α) (d : α) := x.getD d
def soroban_sdk.address.Address.require_auth (k : StellarAsset.Address) : Result Unit :=
  fun ctx => requireAuth ctx k.toStrKey
structure Env (κ ν : Type) where
  kc : KeyCodec κ
  vc : ValCodec ν

variable {κ ν : Type}
def soroban_sdk.env.Env.storage (env : Env κ ν) : Result (Env κ ν) := pure env
def target (env : Env κ ν) (ctx : Context) (k : κ) : Cell κ ν :=
  ⟨ctx, .DURABILITY, env.kc, env.vc, k⟩
def soroban_sdk.storage.Storage.DURABILITY (env : Env κ ν) : Result (Env κ ν) := pure env
structure core.ops.function.FnOnce (α β γ : Type) where
  call_once : α → β → Result γ
def soroban_sdk.storage.CLASS.update (_ _ _ : Unit)
    (fn : core.ops.function.FnOnce ν (Option ν) ν) (env : Env κ ν) (k : κ) (v : ν) : Result ν :=
  fun ctx => (target env ctx k).update (fun old => fn.call_once v old ctx)
abbrev soroban_env_common.error.Error := HostError
abbrev core.result.Result (α ε : Type) := Except ε α
def core.result.Result.Ok (a : α) : core.result.Result α ε := .ok a
def lift (a : α) : Result α := pure a
def soroban_sdk.storage.CLASS.try_update (_ _ _ : Unit)
    (fn : core.ops.function.FnOnce ν (Option ν) (Except HostError ν))
    (env : Env κ ν) (k : κ) (v : ν) : Result (Except HostError ν) :=
  fun ctx => (target env ctx k).tryUpdate (fun old => fn.call_once v old ctx)
def soroban_sdk.storage.CLASS.extend_ttl_with_limits (_ : Unit) (env : Env κ ν)
    (k : κ) (deadline lo hi : UInt32) : Result Unit :=
  fun ctx => (target env ctx k).extend (.limited deadline lo hi)
def soroban_sdk.storage.CLASS.extend_ttl (_ : Unit) (env : Env κ ν) (k : κ)
    (threshold deadline : UInt32) : Result Unit :=
  fun ctx => (target env ctx k).extendTtl threshold deadline
def soroban_sdk.storage.CLASS.set (_ _ : Unit) (env : Env κ ν) (k : κ) (v : ν) : Result Unit :=
  fun ctx => (target env ctx k).set v
def soroban_sdk.storage.CLASS.get (_ _ _ : Unit) (env : Env κ ν) (k : κ) : Result (Option ν) :=
  fun ctx => (target env ctx k).get
def soroban_sdk.storage.CLASS.remove (_ : Unit) (env : Env κ ν) (k : κ) : Result Unit :=
  fun ctx => (target env ctx k).remove
def soroban_sdk.storage.CLASS.has (_ : Unit) (env : Env κ ν) (k : κ) : Result Bool :=
  fun ctx => (target env ctx k).has
"""


def _type(ty, variables):
    if isinstance(ty, str):
        require(ty in SCALARS, "unsupported storage scalar")
        return SCALARS[ty]
    require(isinstance(ty, dict) and len(ty) == 1, "unsupported storage ABI")
    kind, = ty
    data = ty[kind]
    if kind == "udt":
        from .type_compiler import _abi_name
        name = _abi_name(data["name"])
        require(re.fullmatch(r"[A-Z][A-Za-z0-9_]*", name) and
                name not in ("Env", "Bool", "Option", "Unit", "Result", "Cell", "Action", "Context", "State"),
                "unsupported custom type name")
        variables.setdefault(name, f"Custom{len(variables)}")
        return name
    parts = {"map": ("soroban_sdk.map.Map", ["key_type", "value_type"]),
             "vec": ("soroban_sdk.vec.Vec", ["element_type"]), "option": ("Option", ["value_type"])}
    require(kind in parts, "unsupported storage type")
    constructor, fields = parts[kind]
    return "(" + " ".join([constructor, *[_type(data[k], variables) for k in fields]]) + ")"


def _definition(text, root):
    require(re.fullmatch(NAME + r"(?:\." + NAME + r")+", root), "unsupported root")
    crate, name = root.split(".", 1)
    require(f"namespace {crate}" in text.splitlines(), "missing crate namespace")
    matches = re.findall(rf"^def {re.escape(name)}(?=[ :\n])[^\n]*(?:\n +[^\n]+)*", text, re.M)
    require(len(matches) == 1 and ":= do" in matches[0], "expected one extracted do definition")
    return name, matches[0]


def _forward_chain(text, root):
    """Follow exact Aeneas tail calls. Require the same argument order and types."""
    crate = root.split(".", 1)[0]
    seen, methods = set(), []
    while True:
        require(root not in seen, "recursive storage forwarding")
        seen.add(root)
        name, definition = _definition(text, root)
        methods.append((name, definition))
        if _operations(definition):
            break
        sig, body = (" ".join(part.split()) for part in definition.split(":= do", 1))
        args = re.findall(rf"\(({NAME}) : ", sig)
        match = re.fullmatch(rf"({NAME}(?:\.{NAME})*) " + re.escape(" ".join(args)), body)
        require(match and args and not match[1].startswith(("soroban_sdk.", "core.")),
                "no direct storage operation or transparent helper")
        root = crate + "." + match[1]
    expected = None
    for name, definition in methods:
        sig = " ".join(definition.split(":= do", 1)[0].split())
        normalized = re.sub(rf"\({NAME} : ", "(_ : ", sig.removeprefix("def " + name))
        require(expected is None or expected == normalized, "helper signature differs from endpoint")
        expected = normalized
    return methods


def _dictionaries(text):
    """Recognize only nested applications of SDK conversion and debug dictionaries."""
    tokens = re.findall(r"[()]|[^()\s]+", text)
    arity = {}

    def parse():
        require(tokens, "incomplete SDK dictionary")
        app = tokens[0] == "("
        if app:
            tokens.pop(0)
        require(tokens, "missing SDK dictionary")
        word = tokens.pop(0)
        require(re.fullmatch(NAME + r"(?:\." + NAME + r")+", word) and
                (".Insts." in word or word.endswith(".Blanket")), "unsupported dictionary symbol")
        n = 0
        if app:
            while tokens and tokens[0] != ")":
                parse()
                n += 1
            require(tokens and tokens.pop(0) == ")", "unclosed conversion dictionary")
        require(arity.setdefault(word, n) == n, "inconsistent conversion arity")

    count = 0
    while tokens:
        parse()
        count += 1
    return count, arity


def _layout(abi, operation):
    inputs, outputs = abi["inputs"], abi["outputs"]
    arity = {"set": 2, "update": 2, "try_update": 2, "extend_ttl": 3, "extend_ttl_with_limits": 4}
    require(len(inputs) == arity.get(operation, 1), "wrong storage argument count")
    if operation in UPDATE:
        result = "u32" if operation == "update" else {"result": {"ok_type": "u32", "error_type": "error"}}
        require(outputs == [result] and inputs[1]["type"] == "u32", "expected captured u32 and u32 result")
        return inputs[0]["type"], "u32", False
    if operation in EXTEND:
        require(not outputs and all(x["type"] == "u32" for x in inputs[1:]), "wrong TTL ABI")
        return inputs[0]["type"], None, False
    key = inputs[0]["type"]
    if operation == "get":
        require(len(outputs) == 1, "missing getter result")
        if outputs == ["u32"]:
            return key, "u32", True
        require(isinstance(outputs[0], dict) and "option" in outputs[0], "expected optional read")
        return key, outputs[0]["option"]["value_type"], False
    require(outputs == (["bool"] if operation == "has" else []), "wrong storage result")
    return key, inputs[1]["type"] if operation == "set" else None, False


def _direct(definition, abi, operation):
    op, durability = operation["op"], operation["durability"]
    require(op in ("get", "set", "remove", "has", *EXTEND, *UPDATE), "unsupported storage operation")
    require(op not in EXTEND or durability != "instance", "instance TTL uses the contract path")
    require(op != "extend_ttl_with_limits" or durability == "persistent", "limited TTL needs persistent data")
    key, value, default = _layout(abi, op)
    variables = {}
    kt = _type(key, variables)
    vt = _type(value, variables) if value else "Unit"
    signature, body = (" ".join(part.split()) for part in definition.split(":= do", 1))
    inputs = abi["inputs"]
    require(all(re.fullmatch(NAME, arg["name"]) for arg in inputs), "unsupported argument name")
    k = inputs[0]["name"]
    v = inputs[1]["name"] if op in ("set", *UPDATE) else ""
    returns = {"update": "Std.U32", "try_update": TRY_TYPE, "has": "Bool", "get": vt if default else f"(Option {vt})"}
    ret = returns.get(op, "Unit")
    karg = kt[1:-1] if kt.startswith("(") else kt
    varg = vt[1:-1] if vt.startswith("(") else vt
    tail = (f" ({v} : {varg})" if v else "")
    if op in EXTEND:
        tail = "".join(f" ({arg['name']} : Std.U32)" for arg in inputs[1:])
    expected = f" ({k} : {karg})" + tail + f" : Result {ret}"
    match = re.fullmatch(rf"def {NAME}(?:\.{NAME})* \(({NAME}) : soroban_sdk\.env\.Env\)" +
                         re.escape(expected), signature)
    require(match, "extracted storage signature differs from ABI")
    env = match[1]
    authorization = "soroban_sdk.address.Address.require_auth " + k + " "
    auth = body.startswith(authorization)
    if auth:
        require(key == "address" and op == "set", "unsupported authorization")
        body = body[len(authorization):]
    head = (rf"let ({NAME}) ← soroban_sdk\.env\.Env\.storage {env} let ({NAME}) ← "
            rf"soroban_sdk\.storage\.Storage\.{durability} \1 ")
    if default:
        head += rf"let ({NAME}) ← "
    suffix = rf" \2 {k}" + (f" {v}" if v else "")
    if op in EXTEND:
        suffix += "".join(" " + arg["name"] for arg in inputs[1:])
    if op in UPDATE:
        callback = _callback_name(signature.split()[1], op)
        suffix = " " + re.escape(callback) + suffix
    if default:
        suffix += r" ok \(core\.option\.Option\.unwrap_or \3 0#u32\)"
    decl = rf"soroban_sdk\.storage\.{durability.title()}\.{op}"
    match = re.fullmatch(head + decl + r" (.+)" + suffix, body)
    require(match, "storage operation is not a direct ABI argument access")
    count, arities = _dictionaries(match.groups()[-1])
    require(count == {"set": 2, "get": 3, "update": 3, "try_update": 3}.get(op, 1), "wrong dictionary count")
    return dict(**operation, key=k, key_type=key, type=value, value=v or None, authorize=k if auth else None,
                default=0 if default else None, dictionaries=arities), variables, kt, vt


def _codec_plan(schema, binding):
    """Compile both stored types and all nested map key instances."""
    from . import codec_generator, type_compiler
    key, value = binding["key_type"], binding["type"]
    map_keys = []

    def visit(ty):
        if not isinstance(ty, dict):
            return
        if "map" in ty:
            k = ty["map"]["key_type"]
            visit(k)
            if k not in map_keys:
                map_keys.append(k)
            visit(ty["map"]["value_type"])
        elif "vec" in ty:
            visit(ty["vec"]["element_type"])
        elif "option" in ty:
            visit(ty["option"]["value_type"])

    visit(key)
    visit(value)
    slots = [dict(type=type_compiler._abi_ty(ty) if ty is not None else "()")
             for ty in [key, value, *map_keys]]
    # The optional getter ABI describes Option<V>, but the stored cell
    # contains V. Only successful decoding of the cell is wrapped in Some.
    model = dict(schema or {"types": [], "diagnostics": []},
                 functions=[dict(name="Storage", inputs=slots, outputs=[])])
    plan = codec_generator.plan(model)
    require(not plan["diagnostics"], "storage codecs unavailable: " + "; ".join(plan["diagnostics"]))
    terms = [plan["abi_codecs"][f"Storage::input:{i}"] for i in range(len(slots))]
    instances = [f"instance : HasCodec {_type(key, {})} := ⟨{codec}⟩"
                 for key, codec in zip(map_keys, terms[2:])]
    return plan, terms, instances


def _callback(text, types, name, op):
    """Pin the closure capture type, implementation and FnOnce dictionary."""
    stem = name + ".closure"
    shape = f"@[reducible]\ndef {stem} := Std.U32"
    require(types and types.splitlines().count(f"def {stem} := Std.U32") == 1 and shape in types,
            "unsupported closure captures")
    fn = _callback_name(name, op)
    bodies = re.findall(rf"^def(?: |\n  ){re.escape(fn)}\.call_once\n(?: +[^\n]+\n)+", text, re.M)
    require(len(bodies) == 1, "missing or ambiguous closure body")
    result = "Std.U32" if op == "update" else TRY_TYPE
    signature = f"def {fn}.call_once (c : {stem}) (tupled_args : Option Std.U32) : Result {result} := do "
    body = " ".join(bodies[0].split())
    if op == "update":
        variants = {"ok c": "replace", "ok (core.option.Option.unwrap_or tupled_args c)": "default"}
    else:
        variants = {"ok (core.result.Result.Ok c)": "replace",
                    "let i ← lift (core.option.Option.unwrap_or tupled_args c) ok (core.result.Result.Ok i)": "default"}
    require(body.startswith(signature) and body[len(signature):] in variants,
            "unsupported captured closure behavior")
    dictionaries = re.findall(rf"^@\[reducible\]\ndef(?: |\n  ){re.escape(fn)}\s+:[^}}]+}}", text, re.M)
    expected = (f"@[reducible] def {fn} : core.ops.function.FnOnce {stem} (Option Std.U32) {result} "
                f":= {{ call_once := {fn}.call_once }}")
    require(len(dictionaries) == 1 and " ".join(dictionaries[0].split()) == expected,
            "closure dictionary does not bind the selected implementation")
    return [shape, bodies[0], dictionaries[0]], variants[body[len(signature):]]


def generate(text, root, abi, schema=None, types=None):
    """Return Lean source, audited theorem names and interpreted storage binding."""
    chain = _forward_chain(text, root)
    name = chain[0][0]
    definition = chain[-1][1]
    operations = _operations(definition)
    require(len(operations) == 1, "need one direct storage operation")
    helper_args = re.findall(rf"\(({NAME}) : ", " ".join(definition.split(":= do", 1)[0].split()))[1:]
    require(len(helper_args) == len(abi["inputs"]), "storage method argument count differs from ABI")
    outer_args = re.findall(rf"\(({NAME}) : ", " ".join(chain[0][1].split(":= do", 1)[0].split()))[1:]
    require(outer_args == [arg["name"] for arg in abi["inputs"]], "storage method argument names differ")
    helper_abi = dict(abi, inputs=[dict(arg, name=n) for arg, n in zip(abi["inputs"], helper_args)])
    binding, variables, kt, vt = _direct(definition, helper_abi, operations[0])
    binding["helpers"] = [q for q, _ in chain[1:]]
    renames = dict(zip(helper_args, outer_args))
    for label in ("key", "value", "authorize"):
        if binding[label] is not None:
            binding[label] = renames[binding[label]]
    op, d = binding["op"], binding["durability"]
    plan, terms, instances = _codec_plan(schema, binding)
    binding.update(codecs=plan["abi_codecs"], assumptions=plan["assumptions"])
    code = [HEADER.replace("DURABILITY", d).replace("CLASS", d.title()).replace("@CODECS@", plan["source"])]
    for symbol, n in sorted(binding["dictionaries"].items()):
        # Dictionary terms are deliberately opaque at this layer. Their
        # representations are supplied by the cell's typed codecs instead.
        code.append(f"def {symbol}" + " (_ : Unit)" * n + " := ()")
    for udt in variables:
        require(udt in plan["codecs"], "missing custom storage codec")
        code.append(f"abbrev {udt} := SrblTypes.T_{udt}")
    code += instances
    if op in UPDATE:
        callback, binding["callback"] = _callback(text, types, chain[-1][0], op)
        code += callback
    if op == "extend_ttl":
        binding.update(threshold=outer_args[1], extend_to=outer_args[2])
    if op == "extend_ttl_with_limits":
        binding.update(extend_to=outer_args[1], minimum=outer_args[2], maximum=outer_args[3])
    code += [f'local notation "soroban_sdk.env.Env" => Env {kt} {vt}', *(body for _, body in reversed(chain))]
    args = f"(ctx : Context) (k : {kt})"
    tail = ""
    if op in ("set", *UPDATE):
        args += f" (v : {vt})"
        tail = " v"
    if op == "extend_ttl":
        args += " (threshold deadline : UInt32)"
        tail = " threshold deadline"
        extension = ".threshold threshold deadline"
    if op == "extend_ttl_with_limits":
        args += " (deadline lo hi : UInt32)"
        tail = " deadline lo hi"
        extension = ".limited deadline lo hi"
    code += [f"abbrev kc := {terms[0]}.toKeyCodec", f"abbrev vc := {terms[1]}"]
    world = "(Env.mk kc vc)"
    cell = f"(target {world} ctx k)"
    call = f"({name} {world} k{tail} ctx)"
    action = f"{cell}.{op}" + (" v" if op == "set" else "")
    if op == "extend_ttl":
        action = f"{cell}.extendTtl threshold deadline"
    if op == "extend_ttl_with_limits":
        action = f"{cell}.extend ({extension})"
    if op in UPDATE:
        rhs = "v" if binding["callback"] == "replace" else "old.getD v"
        action = f"{cell}.update (fun old => pure ({rhs}))"
        if op == "try_update":
            action = f"{cell}.tryUpdate (ε := HostError) (fun old => pure (.ok ({rhs})))"
    if binding["authorize"]:
        action = f"(do requireAuth ctx k.toStrKey; {action} : Action Unit)"
    if binding["default"] is not None:
        action = f"(do let o ← {action}; pure (o.getD 0) : Action UInt32)"
    claims = ["transition", "rollback"]
    code += [f"""
theorem transition {args} : {call} = {action} := by rfl

theorem rollback {args} (s t : State) (e : HostError)
    (failed : runTx {call} s = (.error e, t)) :
    t.store = s.store ∧ t.contractTtl = s.contractTtl :=
  failed_storage failed
"""]
    if op in EXTEND:
        claims.append("deadline")
        code.append(f"""
theorem deadline {args} (s t : State)
    (saved : {call}.run s = (.ok (), t)) :
    SorobanLean.SDK.InstanceTtl.Extended ctx.time ({extension})
      (projectStorage s.contractTtl s.store {cell}.slot) (t.store {cell}.slot) ∧
    ∀ {{K V : Type}} (other : Cell K V), refOfSlot other.slot = none →
      other.read t = other.read s ∧ other.present t = other.present s :=
  ⟨{cell}.extend_deadline (ext := {extension}) saved,
   fun other ordinary => {cell}.extend_preserves_reads other
     (ext := {extension}) ordinary saved⟩
""")
    elif op in UPDATE:
        law = "update_success" if op == "update" else "tryUpdate_success"
        value = "r" if op == "update" else "(Except.ok (ε := HostError) r)"
        out = "(" + rhs + ")" if op == "update" else f"(Except.ok (ε := HostError) ({rhs}))"
        claims.append("updated")
        code.append(f"""
theorem updated {args} (s t : State) (r : UInt32)
    (ok : {call}.run s = (.ok {value}, t)) :
    (∃ old, {cell}.read s = .ok old ∧ r = {rhs}) ∧
      {cell}.read t = .ok (some r) ∧
      ∀ {{K V : Type}} (other : Cell K V), other.slot ≠ {cell}.slot →
        other.read t = other.read s := by
  rw [transition, Cell.{law}] at ok
  obtain ⟨old, mid, read, cb, saved⟩ := ok
  change (Except.ok {out}, s) = (Except.ok {value}, mid) at cb
  cases cb
  exact ⟨⟨old, read, rfl⟩, {cell}.set_readback saved, fun other ne => {cell}.set_frame other ne saved⟩
""")
    elif op in ("set", "remove"):
        claims.append("effect")
        value = "some v" if op == "set" else "none"
        if binding["authorize"]:
            before = "mid"
            start = f"""  change ((do requireAuth ctx k.toStrKey; {cell}.set v : Action Unit).run s) = _ at ok
  rw [runThen] at ok
  cases h : (requireAuth ctx k.toStrKey).run s with
  | mk outcome mid =>
    cases outcome with
    | error err => simp [h, ExceptT.bindCont, pure, StateT.pure] at ok; cases ok
    | ok u =>
      cases u
      simp only [h, ExceptT.bindCont] at ok
      refine ⟨mid, rfl, ?_⟩
      """
            extra = "∃ mid, (requireAuth ctx k.toStrKey).run s = (.ok (), mid) ∧\n      "
        else:
            before, start, extra = "s", "  ", ""
        code.append(f"""
theorem effect {args} (s t : State)
    (ok : {call}.run s = (.ok (), t)) :
    {extra}{cell}.read t = .ok ({value}) ∧
      ∀ {{K V : Type}} (other : Cell K V), other.slot ≠ {cell}.slot →
        other.read t = other.read {before} := by
{start}exact ⟨{cell}.{op}_readback ok, fun other ne => {cell}.{op}_frame other ne ok⟩
""")
    else:
        claims.append("lookup")
        answer = f"{cell}." + ("read s" if op == "get" else "present s")
        proof = "rfl"
        if binding["default"] is not None:
            proof = f"by rw [transition, runThen, Cell.get_run]; cases h : {answer} <;> rfl"
            answer = f"({answer}).map (fun o => o.getD 0)"
        code.append(f"theorem lookup {args} (s : State) : {call}.run s = ({answer}, s) := {proof}")
    names = ["StorageBinding." + claim for claim in claims]
    code += ["end StorageBinding", theorem_commands(names, True), "#assert_module_standard_axioms", ""]
    return "\n".join(code), plan["theorems"] + names, binding


def _operations(text):
    return [dict(durability=d.lower(), op=op) for d, op in OPERATION.findall(text)]


def _subject(scan, project, ep, graph):
    from .extraction import link_sources
    require(graph["root"] is not None, "missing original dispatcher linkage")
    node, = [n for n in graph["nodes"] if n["id"] == graph["root"]]
    require(node["local"] and node["body_available"], "missing original method")
    if ep.get("codec_translation"):
        origin = ep["codec_translation"]
        root = origin["lean"]
        attempt, = [a for a in project["attempts"] if a["mode"] == "codec"
                    and a.get("endpoint") == ep["name"] and a["status"] == "generated"]
    else:
        root, origin = native_origin(ep)
        attempt, = [a for a in project["attempts"] if a["mode"] == "native"
                    and a.get("lean") == origin["artifact"] and a["status"] == "generated"]
    require(root.endswith("." + ep["name"]) and node["path"] == origin["rust"]
            and all(node[k] == origin[k] for k in ("file", "span")), "changed dispatch target")
    require(ep["name"] == ep["abi"]["name"], "mismatched ABI")
    funs = Path(attempt["lean"])
    workspace = Path(scan["workspace"]).resolve()
    src = (workspace / origin["file"]).resolve()
    require(src.is_relative_to(workspace), "method outside workspace")
    wasm = Path(project["wasm"]["path"])
    llbc = funs.parent.parent / "contract.llbc"
    require(funs.resolve().is_relative_to(wasm.resolve().parent) and
            llbc.resolve().is_relative_to(wasm.resolve().parent), "unexpected extraction location")
    pins = {funs: attempt["artifacts"]["EndpointScan/Funs.lean"],
            llbc: attempt["artifacts"]["contract.llbc"], wasm: project["wasm"]["sha256"],
            workspace / "Cargo.lock": scan["lockfile"]["after_sha256"], src: digest(src),
            wasm.parent / "native/contract.llbc": graph["llbc_sha256"]}
    typed = funs.with_name("Types.lean")
    pins[typed] = attempt["artifacts"]["EndpointScan/Types.lean"]
    pins.update(diverging_calls.pins(llbc))
    require(all(pin == digest(file) for file, pin in pins.items()), "changed storage proof inputs")
    # Span matches can survive edits of the same length. Check the actual
    # source captured by both the original and selected Charon passes.
    for artifact in {llbc, wasm.parent / "native/contract.llbc"}:
        files = json.loads(artifact.read_bytes())["translated"]["files"]
        local = [f["contents"] for f in files if f and f["name"].get("Local") == origin["file"]]
        require(local == [src.read_text()], "method source differs from Charon input")
    methods = link_sources(llbc, funs, full_span=True)
    matches = [method for method in methods if method["local"] and method["body_available"]
               and all(method[k] == node[k] for k in ("path", "file", "span"))]
    require(len(matches) == 1 and matches[0]["lean_candidates"] == [root], "ambiguous translated method")
    return root, funs, pins, methods, dict(mode=attempt["mode"], source=origin["file"], span=origin["span"],
        types_sha256=pins[typed],
        sdk=project["project"]["sdk"], features=project["project"].get("feature_flags", []),
        abi_sha256=fingerprint(ep["abi"]), source_sha256=pins[src], wasm_sha256=pins[wasm],
        lock_sha256=scan["lockfile"]["after_sha256"], llbc_sha256=pins[llbc], lean_sha256=pins[funs],
        compatibility=bool(origin.get("compatibility")), opaque_callees=origin.get("opaque_callees", []))


def _validate_helpers(root, chain, methods, deps, workspace, pins):
    """Each forwarded call must also be a static edge in unscoped Charon."""
    nodes = {n["id"]: n for n in deps["nodes"]}
    parent = nodes[deps["root"]]
    crate = root.split(".", 1)[0]
    for name, _ in chain[1:]:
        helper, = [f for f in methods if f["local"] and f["body_available"]
                   and f["lean_candidates"] == [crate + "." + name]]
        parent, = [nodes[i] for i in parent["calls"] if nodes[i]["local"] and nodes[i]["body_available"]
                   and all(nodes[i][k] == helper[k] for k in ("path", "file", "span"))]
        path = (workspace / parent["file"]).resolve()
        require(path.is_relative_to(workspace.resolve()), "storage helper outside workspace")
        pins[path] = digest(path)


def _prove(program, names, library, directory):
    directory.mkdir()
    results = []
    for stem in ("Proof", "Replay"):
        path = directory / stem / "StorageProof.lean"
        path.parent.mkdir()
        log = path.with_suffix(".log")
        path.write_text(program)
        run(["lake", "env", "lean", "-R", path.parent.resolve(), path.resolve()], library, log, timeout=180)
        require(path.read_text() == program, "changed generated storage binding")
        results.append(statement_hashes(log, names))
    require(results[0] == results[1], "replay changed theorem statements")
    return dict(statements=results[0], replay="passed", proof_sha256=digest(path),
                directory=directory.name)


def bind(scan: dict, library: Path, out: Path) -> dict:
    """Emit every ABI endpoint, including missing extractions and opaque dependencies."""
    from .helper_graph import graph
    out.mkdir(parents=True)
    graphs = graph(scan)
    rows = {}
    ready = False
    schemas = {}
    modules = ["SDK.TypedStorage", "SDK.ScalarCodec", "ProofAudit", "SDK.TypedStorageLaws",
               "SDK.CollectionProjection", "SDK.PrimitiveCodecs", "SDK.ConversionTheorems",
               "SDK.EnumCodec", "SDK.EnumBoundary", "SDK.FieldFrame"]
    errors = (CheckError, OSError, KeyError, TypeError, ValueError, IndexError, RecursionError,
              subprocess.SubprocessError)
    for package, project in sorted(scan["packages"].items()):
        for ep in sorted(project["endpoints"], key=lambda e: e["name"]):
            target = package + "::" + ep["name"]
            require(target not in rows, "duplicate storage endpoint")
            deps = graphs[target]
            row = rows[target] = dict(status="open", operations=[], dependency_graph=deps,
                                      correspondence="open", assumptions=[], diagnostics=[])
            try:
                root, funs, pins, methods, subject = _subject(scan, project, ep, deps)
                text = funs.read_text()
                row.update(root=root, subject=subject)
                chain = _forward_chain(text, root)
                method = chain[-1][1]
                row["operations"] = _operations(method)
                if len(chain) > 1:
                    _validate_helpers(root, chain, methods, deps, Path(scan["workspace"]), pins)
                from . import storage_records, type_compiler
                if package not in schemas:
                    crate = (Path(scan["workspace"]) / project["project"]["contract"]).parent
                    schemas[package] = type_compiler.extract(Path(project["wasm"]["path"]), crate=crate)
                schema = schemas[package]
                require(schema["wasm_sha256"] == subject["wasm_sha256"], "schema artifact changed")
                subject["schema_sha256"] = fingerprint(schema)
                registry = re.search(r"\bsoroban_sdk\.map\.Map\.(?:get|new)\s", method)
                compiler = storage_records.generate if registry else generate
                extra = {}
                if row["operations"][0]["op"] in UPDATE:
                    require(len(chain) == 1, "indirect callback linkage remains open")
                    parent, = [n for n in deps["nodes"] if n["id"] == deps["root"]]
                    callback, = [n for n in deps["nodes"] if n["id"] in parent["closures"]]
                    label = _callback_name(root, row["operations"][0]["op"]) + ".call_once"
                    linked, = [m for m in methods if m["local"] and m["body_available"]
                               and label in m["lean_candidates"]]
                    require(all(callback[k] == linked[k] for k in ("path", "file", "span")),
                            "mismatched closure target")
                    extra["types"] = funs.with_name("Types.lean").read_text()
                program, names, binding = compiler(text, root, ep["abi"], schema, **extra)
                rewrite = diverging_calls.evidence(funs.parent.parent / "contract.llbc")
                row.update(binding=binding, assumptions=ASSUMPTIONS + binding.get("assumptions", []) +
                           ep.get("codec_translation", {}).get("assumptions", []) + rewrite.get("assumptions", []))
                if rewrite:
                    row["llbc_rewrite"] = rewrite["llbc_rewrite"]
                for mod in modules:
                    src = library / "SorobanLean" / (mod.replace(".", "/") + ".lean")
                    pins[src] = digest(src)
                if not ready:
                    run(["lake", "build", *["SorobanLean." + mod for mod in modules]], library,
                        out / "build.log", timeout=600)
                    ready = True
                receipt = _prove(program, names, library, out / str(len(rows) - 1))
                require(all(pin == digest(file) for file, pin in pins.items()), "storage proof inputs changed")
                row.update(receipt, status="checked_under_model", level="L2",
                           models={str(p.relative_to(library)): pin for p, pin in pins.items()
                                   if p.is_relative_to(library / "SorobanLean")})
            except errors as exc:
                row["diagnostics"].append(str(exc).replace(str(out), "."))
    report = dict(format=FORMAT, endpoints=rows, correspondence="open",
                  status="checked_under_model" if rows and all(
                      row["status"] == "checked_under_model" for row in rows.values()) else "open")
    report["sha256"] = fingerprint(report)
    write_json(out / "report.json", report)
    return report
