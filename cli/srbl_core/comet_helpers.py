"""Rebind a Comet wrapper to actual local definitions after a checked panic retry.

Only conditional checks can be produced here. Normalized LLBC and the typed
SDK interpretation cannot earn credit as unmodified source translations.
"""
import json
from hashlib import sha256
from pathlib import Path
import re

from . import diverging_calls
from .comet_proofs import _definitions
from .evidence import fingerprint
from .execution import digest, require

_ROOT = "c_pool.comet.CometPoolContract.gulp"
_EXEC = "c_pool.call_logic.pool.execute_gulp"
_CALLBACK = _EXEC + ".closure.Insts.CoreOpsFunctionFnOnceTupleRecord"
_READ = "c_pool.metadata.read_record"
_WRITE = "c_pool.metadata.write_record"
_NAMES = ["c_pool.storage_types." + s for s in
          ("DAY_IN_LEDGERS", "SHARED_BUMP_AMOUNT", "SHARED_LIFETIME_THRESHOLD")] + [
            _READ, _WRITE, _CALLBACK + ".call_once", _CALLBACK, _EXEC, _ROOT]

_PREFIX = """namespace Gulp
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
abbrev Address := Nat
abbrev Std.I128 := BitVec 128
abbrev u32 := 32
structure Std.U32 where
  bits : BitVec 32
local instance : Coe (BitVec u32) Std.U32 where coe := fun x => ⟨x⟩
"""

_SDK = """
abbrev Entry := c_pool.storage_types.Record
abbrev Entries := Address → Option Entry
inductive Lease where
  | instance
  | records
structure Ledger where
  records : Option Entries
  contract : Address
  tokenBalance : Address → Address → Std.I128
  requests : List (Lease × Nat × Nat)
def Result (α : Type) := Ledger → Option (α × Ledger)
def ok (x : α) : Result α := fun s => some (x,s)
def seqBind (f : Result α) (g : α → Result β) : Result β := fun s =>
  match f s with
  | none => none
  | some (x,t) => g x t
local instance : Monad Result where
  pure := ok
  bind := seqBind
def panic := ()
def fail (_ : Unit) : Result α := fun _ => none
def narrow (v : Nat) : Result Std.U32 :=
  if v < 4294967296 then ok ⟨BitVec.ofNat 32 v⟩ else fail panic
local instance : HMul (BitVec u32) Std.U32 (Result Std.U32) where
  hMul x y := narrow (x.toNat * y.bits.toNat)
local instance : HSub Std.U32 Std.U32 (Result Std.U32) where
  hSub x y := if y.bits.toNat ≤ x.bits.toNat then narrow (x.bits.toNat - y.bits.toNat)
              else fail panic

abbrev soroban_sdk.address.Address := Gulp.Address
abbrev soroban_sdk.env.Env := Unit
abbrev soroban_sdk.map.Map (A V : Type) := A → Option V
def soroban_sdk.env.Env.storage (_ : Unit) := ok ()
def soroban_sdk.storage.Storage.instance (_ : Unit) := ok ()
def soroban_sdk.storage.Storage.persistent (_ : Unit) := ok ()
def core.option.Option.Insts.Soroban_sdkUnwrapUnwrapOptimized.unwrap_optimized
    (v : Option α) : Result α := fun s => v.map (fun x => (x,s))
def soroban_sdk.address.Address.Insts.CoreCloneClone.clone (a : Address) := ok a

inductive Key where | allRecordData
def c_pool.storage_types.DataKey.AllRecordData := Key.allRecordData
def soroban_sdk.storage.Persistent.get (_ _ _ _ : Unit) (_ : Key) : Result (Option Entries) :=
  fun s => some (s.records,s)
def soroban_sdk.storage.Persistent.set (_ _ _ : Unit) (_ : Key) (m : Entries) : Result Unit :=
  fun s => some ((),{s with records := some m})
def request (l : Lease) (x y : Std.U32) : Result Unit := fun s =>
  some ((),{s with requests := (l,x.bits.toNat,y.bits.toNat) :: s.requests})
def soroban_sdk.storage.Instance.extend_ttl (_ : Unit) := request .instance
def soroban_sdk.storage.Persistent.extend_ttl (_ _ : Unit) (_ : Key) := request .records
def soroban_sdk.map.Map.get (_ _ _ _ : Unit) (m : Entries) (a : Address) := ok (m a)
def soroban_sdk.map.Map.set (_ _ _ _ : Unit) (m : Entries) (a : Address) (r : Entry) : Result Entries :=
  ok (fun k => if k = a then some r else m k)
def soroban_sdk.env.Env.current_contract_address (_ : Unit) : Result Address := fun s => some (s.contract,s)
def soroban_sdk.token.TokenClient.new (_ : Unit) (t : Address) := ok t
def soroban_sdk.token.TokenClient.balance (t a : Address) : Result Std.I128 :=
  fun s => some (s.tokenBalance t a,s)

def soroban_sdk.env.IntoVal.Blanket (_ _ : Unit) := ()
def soroban_sdk.env.FromVal.Blanket (_ _ : Unit) := ()
def soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever := ()
def soroban_env_common.val.ConversionError.Insts.CoreFmtDebug := ()
def soroban_env_common.val.Val.Insts.Soroban_env_commonConvertTryFromValEnvDataKeyConversionErrorNever := ()
def soroban_env_common.val.Val.Insts.Soroban_env_commonConvertTryFromValEnvMapNeverNever (_ _ _ _ : Unit) := ()
def soroban_env_common.val.Val.Insts.Soroban_env_commonConvertTryFromValEnvAddressConversionErrorNever := ()
def soroban_sdk.address.Address.Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever := ()
def soroban_env_common.val.Val.Insts.Soroban_env_commonConvertTryFromValEnvRecordConversionErrorNever := ()
def c_pool.storage_types.Record.Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever := ()
def soroban_sdk.map.Map.Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever (_ _ _ _ : Unit) := ()

structure core.ops.function.FnOnce (A B C : Type) where
  call_once : A → B → Result C
abbrev c_pool.call_logic.pool.execute_gulp.closure := Unit
def core.option.Option.unwrap_or_else (f : core.ops.function.FnOnce Unit Unit Entry)
    (v : Option Entry) (e : Unit) : Result Entry := v.elim (f.call_once e ()) ok
def soroban_env_common.error.Error.Insts.CoreConvertFromError := ()
def core.convert.IntoFrom (_ : Unit) := ()
def soroban_sdk.env.Env.panic_with_error (_ _ _ : Unit) : Result Empty := fail panic
def c_pool.error.Error.ErrNotBound := ()

"""
_STATEMENT = """∀ (s : Ledger) (t : Address) (m : Entries) (r : Entry),
    s.records = some m → m t = some r →
    c_pool.comet.CometPoolContract.gulp () t s =
    some ((),{s with
         records := some (fun k => if k = t then some {r with balance := s.tokenBalance t s.contract} else m k)
         requests := (.records,518400,535680) :: (.records,518400,535680) ::
                     (.instance,518400,535680) :: s.requests})"""

_PROOF = """by
  intro s t m r hs hr
  cases s with
  | mk records contract tokenBalance requests =>
    simp only at hs
    subst records
    have threshold : c_pool.storage_types.SHARED_LIFETIME_THRESHOLD = ok ⟨518400⟩ := by rfl
    have bump : c_pool.storage_types.SHARED_BUMP_AMOUNT = ok ⟨535680⟩ := by rfl
    simp only [c_pool.comet.CometPoolContract.gulp, c_pool.call_logic.pool.execute_gulp,
      c_pool.metadata.read_record, soroban_sdk.map.Map.get, soroban_sdk.storage.Persistent.get,
      soroban_sdk.storage.Storage.persistent, soroban_sdk.storage.Storage.instance, soroban_sdk.env.Env.storage,
      soroban_sdk.storage.Persistent.extend_ttl, soroban_sdk.storage.Instance.extend_ttl, request,
      threshold, bump,
      core.option.Option.Insts.Soroban_sdkUnwrapUnwrapOptimized.unwrap_optimized,
      soroban_sdk.address.Address.Insts.CoreCloneClone.clone, bind, seqBind, ok, Option.map, hr]
    rfl"""

def _slice(modules):
    records = re.findall(r"^structure c_pool\.storage_types\.Record where(?:\n +[^\n]+)+",
                         modules["Types.lean"], re.M)
    require(len(records) == 1, "expected the concrete record type")
    definitions = _definitions(modules["Funs.lean"], _NAMES)
    # Aeneas closes trait dictionaries with a brace at column zero.
    callback = definitions[_CALLBACK] + "\n}"
    require(modules["Funs.lean"].count(callback) == 1, "invalid callback dictionary")
    definitions[_CALLBACK] = callback
    return dict(record=records[0], **definitions)


def _template(sliced):
    prelude = _PREFIX + sliced["record"] + "\n" + _SDK + "\n\n".join(sliced[n] for n in _NAMES)
    return dict(name="CometHelpers.gulp", prelude=prelude+"\nend Gulp\nopen Gulp\nset_option maxRecDepth 8192\nset_option maxHeartbeats 3000000\n",
                statement=_STATEMENT, proof=_PROOF)

# These templates instantiate every local definition, including the arithmetic
# helpers. External functions are universally quantified and the proof covers
# the precise branch selected by its premises.
_FROZEN = {"join_pool", "swap_exact_amount_in", "swap_exact_amount_out",
           "dep_tokn_amt_in_get_lp_tokns_out", "dep_lp_tokn_amt_out_get_tokn_in"}
_WITHDRAW = {"wdr_tokn_amt_in_get_lp_tokns_out", "wdr_tokn_amt_out_get_lp_tokns_in"}
_TOKEN = {"transfer_from", "burn_from"}


def _interface(modules):
    from .comet_codec import _interface as sdk
    from .blend_proofs import _FILES
    prelude = sdk(*(modules[f + ".lean"] for f in _FILES))
    # Aeneas' recursive trait default is definitionally a call using
    # partial_cmp; expand each projection to avoid the circular dictionary.
    for field in ("lt", "le", "gt", "ge"):
        prelude = prelude.replace(f"{field} := core.cmp.PartialOrd.{field}.trait_default\n"
                                  "    soroban_sdk.num.I256.Insts.CoreCmpPartialOrdI256\n",
                                  f"{field} := core.cmp.PartialOrd.{field}.default "
                                  "soroban_sdk.num.I256.Insts.CoreCmpPartialOrdI256.partial_cmp\n")
    return prelude


_ADDR = "soroban_sdk.address.Address"
_I = "Std.I128"
_HEAD = ("∀ [host : SDK] (e : soroban_sdk.env.Env) "
         "(s : soroban_sdk.storage.Storage) (i : soroban_sdk.storage.Instance) (lo hi : Std.U32) ")
_START = [
    "soroban_sdk.env.Env.storage e = ok s",
    "soroban_sdk.storage.Storage.instance s = ok i",
    "c_pool.storage_types.SHARED_LIFETIME_THRESHOLD = ok lo",
    "c_pool.storage_types.SHARED_BUMP_AMOUNT = ok hi",
    "soroban_sdk.storage.Instance.extend_ttl i lo hi = ok ()",
]


def _projection(name, variables, premises, result, unfolds):
    names = re.findall(r"\((\w+) :", variables)
    hs = ["h" + str(i) for i in range(len(premises))]
    return dict(name="CometHelpers." + name,
                statement=_HEAD + variables + ",\n" + " →\n".join([*premises, result]),
                proof="by\n  intro sdk e s i lo hi " + " ".join(names + hs) +
                      ("\n  unfold CometCodec.zero at " + hs[-2] if name in (_WITHDRAW | _TOKEN) else "") +
                      "\n  simp only [" + ", ".join(["bind_ok", "bind_fail", "Bool.true_eq", "if_true",
                                                     "if_false", *unfolds, *hs]) + "]")


def _init():
    variables = (f"(controller : {_ADDR}) (tokens : soroban_sdk.vec.Vec {_ADDR}) "
                 "(weights : soroban_sdk.vec.Vec Std.I128) (balances : soroban_sdk.vec.Vec Std.I128) (fee : Std.I128)")
    lookup = """soroban_sdk.storage.Instance.has (soroban_sdk.env.IntoVal.Blanket
      soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever
      (soroban_sdk.env.FromVal.Blanket
      soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever
      soroban_env_common.val.Val.Insts.Soroban_env_commonConvertTryFromValEnvDataKeyConversionErrorNever))
      i c_pool.storage_types.DataKey.Controller = ok true"""
    panic = """soroban_sdk.env.Env.panic_with_error (core.convert.IntoFrom
        soroban_env_common.error.Error.Insts.CoreConvertFromError) e
        c_pool.error.Error.AlreadyInitialized = fail panic"""
    return _projection("init", variables,
                       [f"{_ADDR}.require_auth controller = ok ()", *_START, lookup, panic],
                       "c_pool.comet.CometPoolContract.init e controller tokens weights balances fee = fail panic",
                       ["c_pool.comet.CometPoolContract.init", "c_pool.call_logic.init.execute_init"])


def _pool(name):
    if name == "init":
        return _init()
    if name == "join_pool":
        types = [_I, "soroban_sdk.vec.Vec Std.I128"]
    elif name.startswith("swap"):
        types = [_ADDR, _I, _ADDR, _I, _I]
    else:
        types = [_ADDR, _I, _I]
    variables = f"(user : {_ADDR}) " + " ".join(f"(v{k} : {ty})" for k, ty in enumerate(types))
    args = " ".join(f"v{k}" for k in range(len(types)))
    root = "c_pool.comet.CometPoolContract." + name
    execute = "c_pool.call_logic.pool.execute_" + name
    premises = [f"{_ADDR}.require_auth user = ok ()", *_START]
    if name in _FROZEN:
        premises.append("c_pool.metadata.read_freeze e = ok true")
        error = "ErrFreezeOnlyWithdrawals"
    else:
        premises.append("¬ (v1 > CometCodec.zero)")
        error = "ErrNegativeOrZero"
    premises.append("soroban_sdk.env.Env.panic_with_error (core.convert.IntoFrom "
                    "soroban_env_common.error.Error.Insts.CoreConvertFromError) e "
                    f"c_pool.error.Error.{error} = fail panic")
    return _projection(name, variables, premises, f"{root} e {args} user = fail panic",
                       [root, execute, "CometCodec.zero"])


def _token(name):
    root = "c_pool.comet.CometPoolContract.Insts.Soroban_sdkTokenTokenInterface." + name
    burn = name == "burn_from"
    variables = (f"(owner : {_ADDR}) (spender : {_ADDR}) (amount : {_I}) (left : {_I}) "
                 f"(a : c_pool.storage_types.AllowanceValue) " +
                 (f"(total : {_I})" if burn else f"(recipient : {_ADDR})"))
    premises = [f"{_ADDR}.require_auth spender = ok ()"]
    if burn:
        premises.append("c_pool.metadata.get_total_shares e = ok total")
    premises.extend(["c_pool.token_utility.check_nonnegative_amount amount = ok ()", *_START,
                     f"{_ADDR}.Insts.CoreCloneClone.clone owner = ok owner",
                     f"{_ADDR}.Insts.CoreCloneClone.clone spender = ok spender",
                     "c_pool.allowance.read_allowance e owner spender = ok a",
                     "¬ (a.amount < amount)", "amount > CometCodec.zero",
                     "(a.amount - amount) = ok left"])
    args = "spender owner " + ("" if burn else "recipient ") + "amount"
    rest = ("""  let tu ← soroban_token_sdk.TokenUtils.new e
  let ev ← soroban_token_sdk.TokenUtils.events tu
  soroban_token_sdk.event.Events.burn ev owner amount
  let remaining ← total - amount
  c_pool.metadata.put_total_shares e remaining""" if burn else
            f"""  let dest ← {_ADDR}.Insts.CoreCloneClone.clone recipient
  c_pool.balance.receive_balance e dest amount
  let tu ← soroban_token_sdk.TokenUtils.new e
  let ev ← soroban_token_sdk.TokenUtils.events tu
  soroban_token_sdk.event.Events.transfer ev owner recipient amount""")
    return _projection(name, variables, premises, f"""{root} e {args} = (do
  c_pool.allowance.write_allowance e owner spender left a.expiration_ledger
  c_pool.balance.spend_balance e owner amount
{rest})""", [root, "c_pool.allowance.spend_allowance", "CometCodec.zero"])


_PINS = {
    "init": "1f0009de55baf084f134177a6de5f1dbcf70eb613ec9344e6f348f75a16ee10f",
    "gulp": "bbc8cc5f3991e7a39a0990a6f853cd72cb076b83153905efc22965f9669090f3",
    "join_pool": "ea3c85f39509dde44425df0bc41441e38c03123cc9ad0a82cf8655cb07bbcc2d",
    "swap_exact_amount_in": "f23352a6df19c2e84946cef8e2735b8292b3d4ea840a4b6b8f11cfaed0cd5b80",
    "swap_exact_amount_out": "b3ac3c5734faf2353b5b83cefba89418f8a9a91dbb497ed65db13b3ce3491450",
    "dep_tokn_amt_in_get_lp_tokns_out": "27ba2e662ba808062134aa6edce882529a1f0cd4ad11d595a147e1b20763b1e5",
    "dep_lp_tokn_amt_out_get_tokn_in": "5670685532f7ffeed822c22f07d3ccce56ad930b9a5a8888de1bebf935d2ba61",
    "wdr_tokn_amt_in_get_lp_tokns_out": "bf3e505f0de5ba230f5df071b3369034c083fcd7165dd4e873e532f0b5076037",
    "wdr_tokn_amt_out_get_lp_tokns_in": "9abd6172161d7416f143cef1209dbfbc8d48e873dd553e14589d0f22b90929d4",
    "transfer_from": "ef16817a6bba2ff1b41c733995ea02074cd3e5a179c0428d90b168cdeb1c826e",
    "burn_from": "ec4b6458a7928ab6389058987de250763a4901f6f4bfb65dfd188f27e868f539",
}


def _verify_links(llbc, modules, endpoint, wrapper):
    from tempfile import TemporaryDirectory
    from .extraction import link_sources
    boundary = endpoint["boundary_translation"]
    method = boundary["root"].removeprefix("contracts.")
    with TemporaryDirectory() as tmp:
        lean = Path(tmp) / "Funs.lean"
        lean.write_text(modules["Funs.lean"])
        links = link_sources(llbc, lean, full_span=True)
    require(_definitions(wrapper, [method]) == _definitions(modules["Funs.lean"], [method]),
            "recovered wrapper differs from boundary")
    roots = [r for r in links if r["path"] == boundary["rust"] and r["local"] and r["body_available"]
             and r["file"] == boundary["file"] and r["span"] == boundary["span"]
             and r["lean_candidates"] == [boundary["root"]]]
    require(len(roots) == 1, "unbound recovered method")
    for site in endpoint["closure"]["helpers"]:
        linked = [r for r in links if r["path"] == site["path"] and r["local"] and r["body_available"]
                  and r["file"] == site["file"] and r["span"] == site["span"] and r["lean_candidates"]]
        require(len(linked) == 1, "unresolved recovered helper")


def _bind(scan, name, endpoint):
    from . import unit_recovery
    project = scan["packages"]["contracts"]
    folder = Path(project["wasm"]["path"]).resolve().parent
    boundary = folder.parents[1] / "translation-repair/contracts/boundary"
    report = json.loads((boundary / "report.json").read_bytes())
    original = report["translations"][name]
    require(original == endpoint["boundary_translation"] and original["batch"] == 1 and
            original["status"] == "conditional" and original["local_helpers"], "changed Comet boundary")
    pins = report["attempts"][0]["artifacts"]
    wrapper = (boundary / "batch-1/EndpointScan/Funs.lean").read_bytes()
    require(sha256(wrapper).hexdigest() == pins["EndpointScan/Funs.lean"] and
            digest(boundary / "batch-1/contract.llbc") == pins["contract.llbc"], "modified Comet wrapper")
    retries = [a for a in project["attempts"] if a["mode"] == "codec" and a.get("endpoint") == name
               and a["status"] == "failed" and a["stages"][-1]["stage"] == "aeneas"]
    require(len(retries) == 1, "ambiguous Comet helper retry")
    retry, = retries
    llbc = Path(retry["stages"][-1]["log"]).resolve().parent / "contract.llbc"
    require(llbc.parent.parent == folder and llbc.parent.name.startswith("codec-"), "different LLBC directory")
    diverging_calls.recorded(boundary / "batch-1/contract.llbc")
    modules, b = unit_recovery.generate(llbc, retry["artifacts"]["contract.llbc"])
    require(fingerprint([endpoint["abi_sha256"], endpoint["source"], endpoint["closure"]["sha256"],
                         fingerprint(modules)]) == _PINS[name], "unrecognized recovered Comet definitions")
    _verify_links(llbc, modules, endpoint, wrapper.decode())
    bindings = dict(funs_sha256=pins["EndpointScan/Funs.lean"], llbc_sha256=pins["contract.llbc"],
                    codec_llbc_sha256=b["llbc_sha256"], recovered_llbc_sha256=b["normalized_llbc_sha256"],
                    recovered_funs_sha256=b["funs_sha256"], normalization_sha256=b["normalization_sha256"],
                    recovered_modules_sha256=b["modules_sha256"])
    return modules, bindings


def candidates(scan, target, record, endpoint):
    package, name = target.split("::")
    if package != "contracts" or name not in _PINS or not endpoint.get("boundary_translation"):
        return []
    require(record["entrypoints"] == [target], "different Comet record")
    modules, bindings = _bind(scan, name, endpoint)
    assumptions = [
        "Conditional translation with a panic successor after each terminal diverging SDK call. "
        "The original panic calls are retained. The LLBC change and extraction-only ethnum patch are assumptions.",
        "SDK conversions are opaque. Host equivalence, deployed Wasm behavior and actual ledger effects remain open.",
    ]
    if name == "gulp":
        job = _template(_slice(modules))
        coverage = ("For a present token entry, replace only its balance with the token client's result for "
                    "the pool address. Preserve other fields and entries and request the exact three TTL extensions.")
        assumptions.append("Uses a custom state and failure monad. Addresses denote distinct natural numbers, "
                           "record maps are typed functions and codecs are faithful. Assume successful TTL requests "
                           "and an effect-free token balance query. Only extension requests are modeled.")
    else:
        job = _token(name) if name in _TOKEN else _pool(name)
        job["prelude"] = _interface(modules)
        assumptions.append("The full module is checked against an abstract SDK with the specified call results. "
                           "Default comparison dictionary projections use the extracted partial comparison.")
        if name in _TOKEN:
            coverage = ("For a positive covered spend and successful checked subtraction, sequence an allowance "
                        "write with the difference and original expiry before the remaining balance and event calls.")
        elif name == "init":
            coverage = "An existing controller entry selects the already-initialized error after authorization and TTL."
        elif name in _WITHDRAW:
            coverage = "A nonpositive first amount selects the negative-or-zero error after authorization and TTL."
        else:
            coverage = "A set freeze flag selects the freeze-only-withdrawals error after authorization and TTL."
    bindings["prelude_sha256"] = sha256(job["prelude"].encode()).hexdigest()
    return [dict(job, bindings=bindings, assumptions=assumptions, coverage=coverage, scope="conditional")]
