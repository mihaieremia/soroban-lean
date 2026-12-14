"""Checked Comet projections using verbatim Aeneas methods and local helpers.

The SDK interpretation models a live, well-typed ledger. The theorem is
about the generated method under that interpretation. The external codecs,
host implementation, and correctness of the extraction remain assumptions.
"""
from hashlib import sha256
from pathlib import Path
import re

from . import diverging_calls
from .evidence import fingerprint
from .execution import digest, require
from .extraction import link_sources

_HEADER = """import SorobanLean.ProofAudit
namespace Comet
abbrev Address := Nat
abbrev Std.I128 := BitVec 128
abbrev i128 := 128
abbrev u32 := 32
structure Std.U32 where
  bits : BitVec 32
local instance : Coe (BitVec u32) Std.U32 where coe := fun x => ⟨x⟩
structure Metadata where
  decimal : Std.U32
  name : String
  symbol : String
inductive Lease where
  | instance
  | shares
  | tokens
  | pool (addr : Address)
structure Ledger where
  controller : Option Address
  freeze : Option Bool
  swapFee : Option Std.I128
  tokens : Option (List Address)
  shares : Option Std.I128
  pools : Address → Option Bool
  metadata : Option Metadata
  authorized : Address → Bool
  requests : List (Lease × Nat × Nat)

def Result (α : Type) := Ledger → Option (α × Ledger)
def ok (x : α) : Result α := fun s => some (x, s)
def seqBind (f : Result α) (g : α → Result β) : Result β := fun s =>
  match f s with
  | none => none
  | some (x,t) => g x t
local instance : Monad Result where
  pure := ok
  bind := seqBind
def narrow (v : Nat) : Result Std.U32 :=
  if v < 4294967296 then ok ⟨BitVec.ofNat 32 v⟩ else fun _ => none
local instance : HMul (BitVec u32) Std.U32 (Result Std.U32) where
  hMul x y := narrow (x.toNat * y.bits.toNat)
local instance : HSub Std.U32 Std.U32 (Result Std.U32) where
  hSub x y := if y.bits.toNat ≤ x.bits.toNat then narrow (x.bits.toNat - y.bits.toNat)
              else fun _ => none

abbrev soroban_sdk.address.Address := Comet.Address
abbrev soroban_sdk.env.Env := Unit
abbrev soroban_sdk.vec.Vec := List
abbrev soroban_sdk.string.String := _root_.String
def soroban_sdk.address.Address.require_auth (a : Address) : Result Unit :=
  fun s => if s.authorized a then some ((),s) else none
def soroban_sdk.env.Env.storage (_ : Unit) : Result Unit := ok ()
def soroban_sdk.storage.Storage.instance (_ : Unit) : Result Unit := ok ()
def soroban_sdk.storage.Storage.persistent (_ : Unit) : Result Unit := ok ()
def core.option.Option.Insts.Soroban_sdkUnwrapUnwrapOptimized.unwrap_optimized
    (v : Option α) : Result α := fun s => v.map (fun x => (x,s))
def core.option.Option.unwrap_or (v : Option α) (d : α) := v.getD d

inductive InstanceKey : Type → Type where
  | controller : InstanceKey Address
  | freeze : InstanceKey Bool
  | fee : InstanceKey Std.I128
inductive PersistentKey : Type → Type where
  | shares : PersistentKey Std.I128
  | tokens : PersistentKey (List Address)
  | pool (a : Address) : PersistentKey Bool
abbrev c_pool.storage_types.DataKey.Controller := InstanceKey.controller
abbrev c_pool.storage_types.DataKey.Freeze := InstanceKey.freeze
abbrev c_pool.storage_types.DataKey.SwapFee := InstanceKey.fee
abbrev c_pool.storage_types.DataKey.TotalShares := PersistentKey.shares
abbrev c_pool.storage_types.DataKey.AllTokenVec := PersistentKey.tokens
abbrev DataKeyFactory.IsCpool := PersistentKey.pool
def soroban_sdk.storage.Instance.get (_ _ _ _ : Unit) (k : InstanceKey α) : Result (Option α) :=
  match k with
  | .controller => fun s => some (s.controller,s)
  | .freeze => fun s => some (s.freeze,s)
  | .fee => fun s => some (s.swapFee,s)
def soroban_sdk.storage.Instance.set (_ _ _ : Unit) (k : InstanceKey α) : α → Result Unit :=
  match k with
  | .controller => fun x s => some ((),{s with controller := some x})
  | .freeze => fun x s => some ((),{s with freeze := some x})
  | .fee => fun x s => some ((),{s with swapFee := some x})
def soroban_sdk.storage.Persistent.get (_ _ _ _ : Unit) (k : PersistentKey α) : Result (Option α) :=
  match k with
  | .shares => fun s => some (s.shares,s)
  | .tokens => fun s => some (s.tokens,s)
  | .pool a => fun s => some (s.pools a,s)
def request (l : Lease) (x y : Std.U32) : Result Unit := fun s =>
  some ((), {s with requests := (l,x.bits.toNat,y.bits.toNat) :: s.requests})
def soroban_sdk.storage.Instance.extend_ttl (_ : Unit) := request .instance
def soroban_sdk.storage.Persistent.extend_ttl (_ _ : Unit) (k : PersistentKey α) :=
  request (match k with
    | .shares => .shares
    | .tokens => .tokens
    | .pool a => .pool a)
def soroban_token_sdk.TokenUtils.new (_ : Unit) := ok ()
def soroban_token_sdk.TokenUtils.metadata (_ : Unit) := ok ()
def soroban_token_sdk.metadata.Metadata.get_metadata (_ : Unit) : Result Metadata :=
  fun s => s.metadata.map (fun m => (m,s))

def soroban_sdk.env.IntoVal.Blanket (_ _ : Unit) := ()
def soroban_sdk.env.FromVal.Blanket (_ _ : Unit) := ()
def soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever := ()
def soroban_env_common.val.ConversionError.Insts.CoreFmtDebug := ()
def soroban_env_common.error.Error.Insts.CoreFmtDebug := ()
def soroban_env_common.val.Val.Insts.Soroban_env_commonConvertTryFromValEnvDataKeyConversionErrorNever := ()
def soroban_env_common.val.Val.Insts.Soroban_env_commonConvertTryFromValEnvDataKeyFactoryConversionErrorNever := ()
def soroban_env_common.val.Val.Insts.Soroban_env_commonConvertTryFromValEnvAddressConversionErrorNever := ()
def soroban_env_common.val.Val.Insts.Soroban_env_commonConvertTryFromValEBoolConversionErrorClause0_Clause0_Error
    (_ : Unit) := ()
def soroban_sdk.address.Address.Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever := ()
def soroban_sdk.vec.Vec.Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever (_ _ : Unit) := ()
def I128.Insts.Soroban_env_commonConvertTryFromValEValErrorClause0_Clause0_Error (_ : Unit) := ()
def Bool.Insts.Soroban_env_commonConvertTryFromValEValConversionErrorClause0_Clause0_Error (_ : Unit) := ()

"""

# Dict order follows dependency order in the emitted Lean slice.
_HELPERS = {
    'set_controller': ['read_controller', 'write_controller'],
    'set_freeze_status': ['read_controller', 'write_freeze'],
    'get_total_supply': ['get_total_shares'],
    'get_controller': ['read_controller'],
    'get_swap_fee': ['read_swap_fee'],
    'get_tokens': ['read_tokens'],
    'decimals': ['read_decimal'],
    'name': ['read_name'],
    'symbol': ['read_symbol'],
    'is_c_pool': ['execute_is_c_pool'],
}
_TTL = {'set_controller', 'set_freeze_status', 'get_total_supply', 'get_tokens', 'is_c_pool'}
_METADATA = {'name': 'name', 'symbol': 'symbol', 'decimals': 'decimal'}


def _paths(name):
    is_factory = name == 'is_c_pool'
    package = 'factory' if is_factory else 'contracts'
    root = 'Factory.' if is_factory else 'c_pool.comet.CometPoolContract.'
    if name in _METADATA:
        root += 'Insts.Soroban_sdkTokenTokenInterface.'
    module = 'call_logic.factory.' if is_factory else 'c_pool.metadata.'
    helpers = [module + h for h in _HELPERS[name]]
    constants = []
    if name in _TTL:
        prefix, tag = ('call_logic.factory.', 'LARGE') if is_factory else ('c_pool.storage_types.', 'SHARED')
        constants = [prefix + k for k in ('DAY_IN_LEDGERS', tag + '_BUMP_AMOUNT', tag + '_LIFETIME_THRESHOLD')]
    return package, root + name, helpers, constants


def _definitions(text, names):
    result = {}
    for symbol in names:
        matches = re.findall(rf"^def\s+{re.escape(symbol)}(?=[ :\n])[^\n]*(?:\n +[^\n]+)*", text, re.M)
        require(len(matches) == 1, "missing or ambiguous generated Comet definition")
        result[symbol] = matches[0]
    return result


def _property(name, root):
    if name in _METADATA:
        return (f"∀ s : Ledger, {root} () s = s.metadata.map (fun m => (m.{_METADATA[name]}, s))",
                f"Project the {_METADATA[name]} field or fail on absent metadata.")
    if name == 'get_controller':
        return (f"∀ s : Ledger, {root} () s = s.controller.map (fun a => (a,s))",
                "Read the controller with unchanged state or fail when absent.")
    if name == 'get_swap_fee':
        return (f"∀ s : Ledger, {root} () s = some (s.swapFee.getD 0, s)",
                "Read the swap fee with default zero and unchanged state.")
    if name == 'get_tokens':
        return (f"""∀ s : Ledger, {root} () s =
    s.tokens.map (fun v => (v, {{s with requests := (.tokens,518400,535680) :: s.requests}}))""",
                "Read token addresses with the persistent TTL request or fail when absent.")
    if name in ('get_total_supply', 'is_c_pool'):
        pool = name == 'is_c_pool'
        args = '(s : Ledger) (a : Address)' if pool else '(s : Ledger)'
        field = 'pools a' if pool else 'shares'
        lease = '.pool a,1728000,2073600' if pool else '.shares,518400,535680'
        default = 'false' if pool else '0'
        return (f"""∀ {args}, {root} () {'a ' if pool else ''}s =
    (s.{field}).elim (some ({default}, s))
      (fun v => some (v, {{s with requests := ({lease}) :: s.requests}}))""",
                f"Read {field} with default {default} and request TTL extension only when present.")
    field, ty = ('freeze', 'Bool') if name == 'set_freeze_status' else ('controller', 'Address')
    return (f"""∀ (s : Ledger) (v : {ty}), {root} () v s =
    s.controller.bind (fun a => if s.authorized a then
        some ((), {{s with {field} := some v, requests := (.instance,518400,535680) :: s.requests}})
      else none)""",
            f"Set {field} and request instance TTL only on authorization by the stored controller. Otherwise fail.")


def _template(name, definitions):
    _, root, helpers, _ = _paths(name)
    prelude = _HEADER + "\n\n".join(definitions.values()) + "\nend Comet\nopen Comet\n"
    statement, coverage = _property(name, root)
    tactic = "rfl"
    intro = 's a' if name == 'is_c_pool' else 's v' if name.startswith('set_') else 's'
    if name in _METADATA or name == 'get_total_supply' or name.startswith('set_'):
        tactic = 'cases s with\n  | mk controller freeze swapFee tokens shares pools metadata auth requests =>\n    '
        if name.startswith('set_'):
            tactic += f"""cases controller with
    | none => rfl
    | some a =>
      cases h : auth a <;>
        simp only [{root}, {', '.join(helpers)}, bind, seqBind, ok, Option.map, Option.bind,
          soroban_sdk.env.Env.storage, soroban_sdk.storage.Storage.instance,
          soroban_sdk.storage.Instance.get, soroban_sdk.address.Address.require_auth,
          core.option.Option.Insts.Soroban_sdkUnwrapUnwrapOptimized.unwrap_optimized, h] <;> rfl"""
        else:
            tactic += 'cases shares <;> rfl' if name == 'get_total_supply' else 'cases metadata <;> rfl'
    elif name == 'is_c_pool':
        tactic = f"""cases h : s.pools a <;>
    simp only [{root}, {helpers[0]}, bind, seqBind, ok, soroban_sdk.env.Env.storage,
      soroban_sdk.storage.Storage.persistent, soroban_sdk.storage.Persistent.get, h] <;> rfl"""
    return dict(prelude=prelude, statement=statement, proof=f'by\n  intro {intro}\n  {tactic}',
                coverage=coverage, name='CometProof.' + name)


# Reviewed templates. Pin the exact selected definitions, including whitespace,
# before combining any generated code with the trusted SDK interpretation.
_PINS = {
    "set_controller": "7f4a24f46375f010fb13d8ca77c644f1ec1ce0c29887fea4f49296456850cf31",
    "set_freeze_status": "e94ee28cbcbd796759291eb4dfad834e472a61725df494849d6096a3d9329c73",
    "get_total_supply": "5f1def7b3c2cb0601047d5cd019c6f6042a20cc222ed0993c656a9da366d3e14",
    "get_controller": "7d473586fa2bb667abd08cda5b27cfcf8750a8545b15ce99c49569b75deeb19e",
    "get_swap_fee": "ec5e78d0d675b156ad7b0b615cdd9ca284e9dca36e369873fdb6cb8ad042f2b6",
    "get_tokens": "12dc51ddbf6049366ee3b01cd8b9a81f8cdbcd34f154894e9cbfaa0da07a768d",
    "decimals": "c3889db732747268a58fc6c925acd4701c700ffce5d8acf2701b8d801c7a2a08",
    "name": "70795b84c2a885c5033f5daed58a69b6519f7ff54297d067c048c5841c388ebf",
    "symbol": "83af310ac291d26fd21c340f3353460a97246bbefe48e00863f8aa52441874fe",
    "is_c_pool": "f0e6de6b43ba12b8b92f99f9b2fc9162789f83ff9565fc9dd74231d0ccea0bff",
}
_ASSUMPTIONS = [
    "Trust the pinned Rust, Charon and Aeneas extraction, including the extraction-only ethnum override.",
    "Verbatim Aeneas method and helper definitions are re-elaborated with a state-and-failure monad. "
    "This SDK interpretation assumes atomic rollback on failure and does not prove equivalence to Aeneas.Result.",
    "Address identity uses distinct natural numbers, vectors use lists, i128 uses 128-bit patterns, "
    "u32 uses checked 32-bit arithmetic and metadata strings use Lean strings.",
    "Assume live typed storage, faithful codecs and a fixed per-address authorization decision. "
    "External trait dictionaries are erased. Metadata reads have no side effects.",
    "TTL observations are successful extension requests with exact parameters, not final ledger expirations. "
    "Metering, footprints, restoration, the production host and Wasm correspondence remain open.",
]


def _one(items, reason):
    matches = list(items)
    require(len(matches) == 1, reason)
    return matches[0]


def _bind(scan, target, endpoint):
    package, name = target.split("::")
    _, root, helpers, constants = _paths(name)
    project = scan["packages"][package]
    ep = _one((e for e in project["endpoints"] if e["name"] == name), "ambiguous Comet endpoint")
    closure = endpoint["closure"]
    origin = _one((e for e in ep["evidence"] if e["mode"] == "native"), "expected one native extraction")
    # Isolated TokenInterface translations use the original full-scan dispatcher
    # edge, then the isolated LLBC body with the same Rust location.
    require(ep["status"] == "translated" and origin["origin"] == "crate" and
            ep["generated_roots"] == [closure["root"]] and closure["status"] == "complete" and
            origin["rust"] == closure["root"]["path"] and
            all(origin[k] == closure["root"][k] for k in ("file", "line")) and
            origin["lean"] == [package + "." + root] and not origin["unresolved_calls"] and
            not origin["missing_function_ids"] and fingerprint(ep["abi"]) == endpoint["abi_sha256"],
            "unbound dispatcher, changed ABI or incomplete native Comet extraction")
    path = Path(origin["artifact"]).resolve(strict=True)
    require(path.parent.parent.parent == Path(project["wasm"]["path"]).parent and path.name == "Funs.lean"
            and path.parent.name == "EndpointScan", "unexpected Comet native artifact")
    attempt = _one((a for a in project["attempts"] if a.get("lean") == str(path)
                    and a["mode"] == "native" and a["status"] == "generated"), "missing native attempt")
    llbc = path.parent.parent / "contract.llbc"
    pins = attempt["artifacts"]
    require(digest(path) == pins["EndpointScan/Funs.lean"] and digest(llbc) == pins["contract.llbc"],
            "changed Comet extraction evidence")
    linked = link_sources(llbc, path, full_span=True)
    method = _one((r for r in linked if r["id"] == origin["llbc_id"] and r["local"] and r["body_available"]
                   and r["file"] == origin["file"] and r["span"] == origin["span"] and
                   r["path"] == origin["rust"] and r["lean_candidates"] == origin["lean"]),
                  "method and native dispatch location differ")
    require(len(closure["helpers"]) == len(helpers), "changed Comet helper count")
    for helper in helpers:
        rust = package + "::" + helper.replace(".", "::")
        site = _one((h for h in closure["helpers"] if h["path"] == rust), "missing helper location")
        _one((r for r in linked if r["local"] and r["body_available"] and r["path"] == rust and
              r["lean_candidates"] == [package + "." + helper] and r["id"] in method["calls"] and
              r["file"] == site["file"] and r["span"] == site["span"]), "changed Comet helper edge")
    for source in [endpoint["source"], *closure["helpers"]]:
        workspace = Path(scan["workspace"]).resolve()
        src = workspace / source["file"]
        require(src.resolve(strict=True) == src and src.is_relative_to(workspace) and
                digest(src) == source["source_sha256"], "changed Comet method or helper source file")
    raw = path.read_bytes()
    require(sha256(raw).hexdigest() == pins["EndpointScan/Funs.lean"] and digest(llbc) == pins["contract.llbc"],
            "changed Comet artifact during binding")
    defs = _definitions(raw.decode(), constants + helpers + [root])
    require(fingerprint(defs) == _PINS[name], "unrecognized Comet method, helper or TTL constant")
    bindings = dict(funs_sha256=pins["EndpointScan/Funs.lean"], llbc_sha256=pins["contract.llbc"],
                    definitions_sha256=fingerprint(defs))
    diverging_calls.bind(bindings, llbc)
    return defs, bindings


def candidates(scan, target, record, endpoint):
    package, name = target.split("::")
    if name not in _HELPERS or package != _paths(name)[0] or endpoint["translation"] != "translated":
        return []
    require(record["entrypoints"] == [target], "different Comet record")
    definitions, bindings = _bind(scan, target, endpoint)
    item = _template(name, definitions)
    bindings["prelude_sha256"] = sha256(item["prelude"].encode()).hexdigest()
    rewritten = [diverging_calls.ASSUMPTION] if "charon_llbc_sha256" in bindings else []
    return [dict(item, scope="source", assumptions=rewritten + list(_ASSUMPTIONS), bindings=bindings)]
