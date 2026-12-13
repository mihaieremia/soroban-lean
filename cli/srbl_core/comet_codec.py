"""Parametric Comet endpoint equations with explicit SDK conversion premises.

The roots and local helpers come from the original codec extraction. Opaque
TryFromVal operations remain conditional even when Lean checks a round trip.
"""
from hashlib import sha256
from pathlib import Path
import re

from .blend_proofs import _body, _FILES, _HASHES
from .evidence import fingerprint
from .execution import require


def _hash(text):
    return sha256(text.encode()).hexdigest()


def interface(folder):
    """Elaborate full Aeneas files against a quantified, typed SDK interface."""
    modules = [(Path(folder) / (file + ".lean")).read_text() for file in _FILES]
    return _interface(*modules)


def _interface(types_template, types, funs_template, funs):
    lines = ["""import Aeneas
open Aeneas Aeneas.Std Result ControlFlow Error
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option linter.all false
def CometCodec.zero32 : Std.I32 := 0#i32
def CometCodec.zeroU32 : Std.U32 := 0#u32
def CometCodec.zero : Std.I128 := 0#i128"""]
    for typ in re.finditer(r"^axiom (\S+)(.*) : Type$", types_template, re.M):
        name, param = typ.groups()
        require(param in ("", " (T : Type _)", " (K : Type _) (V : Type _)", " (N : Std.Usize)"),
                "unsupported external type")
        result = name + "".join(" " + v for v in re.findall(r"\((\w+) :", param))
        lines.append(f"inductive {name}{param} where | token : Nat → {result}")
    lines.append(_body(types, "namespace "))
    lines.append(re.search(r"^open \w+$", funs_template, re.M).group())
    lines.append("class SDK where")
    aliases = []
    for index, decl in enumerate(re.finditer(r"^axiom\s+(\S+)(.*?)(?=\n\n|\Z)", funs_template, re.M | re.S)):
        name, signature = decl.groups()
        signature = " ".join(signature.split()).replace("Type _", "Type")
        # A declaration inside soroban_env_common.val can shadow Lean Bool.
        signature = re.sub(r"(?<![.\w])Bool\b", "_root_.Bool", signature)
        params = " ".join(re.findall(r"(?:^|\s)[({](\w+) :", signature))
        lines.append(f"  op{index} {signature}")
        aliases.append(f"abbrev {name} [s : SDK] {signature} := @SDK.op{index} s {params}".rstrip())
    lines.extend(aliases)
    # Expand Aeneas' recursive implementation dictionary for the default
    # comparison field. Its impl_def macro cannot capture a local SDK instance.
    funs = funs.replace("impl_def soroban_sdk.num.I256.Insts.CoreCmpPartialOrdI256 :",
                        "def soroban_sdk.num.I256.Insts.CoreCmpPartialOrdI256 :").replace(
        "gt := core.cmp.PartialOrd.gt.trait_default\n    soroban_sdk.num.I256.Insts.CoreCmpPartialOrdI256\n",
        "gt := core.cmp.PartialOrd.gt.default soroban_sdk.num.I256.Insts.CoreCmpPartialOrdI256.partial_cmp\n")
    lines.extend(["section", "variable [SDK]", _body(funs, "noncomputable section"), "end", "end"])
    return "\n".join(lines) + "\n"


def _pin(endpoint, bindings):
    return fingerprint(dict(abi=endpoint["abi_sha256"], source=endpoint["source"],
                            closure=endpoint["closure"]["sha256"], definitions=bindings))


_PINNED = {
    "contracts::exit_pool": "f642a5699500e5b6ee5f0fe7fe78dfab04774e17c3a28810843f770e4e403b10",
    "contracts::get_balance": "883f67acb4c73287d73caea1c3761261829fcb4f936a9456f282d7a7c664b735",
    "contracts::get_normalized_weight": "cea9205542265ccb7bbec26f98de016b99eeb4b8b3f7437e5693a77369a8468d",
    "contracts::get_spot_price": "5da4dca96fe0fed0e32d4c47d71d99df68a34c618d2a5ce1b4cdff0dbd2be52e",
    "contracts::get_spot_price_sans_fee": "ee888b0bad645e761edeffa4b777daba5cbcf503d159cd158f3e7bb25aca2513",
    "contracts::allowance": "df71e2357ceb66bb3fc401dcb363b9eb7dfc17977904be27985b50bfd300c21e",
    "contracts::approve": "97bbaf95e596e43c107e2268fda557a925b7be27afdebcddcfbeccdf79fb496c",
    "contracts::balance": "cded19b011fa55690752e92da4c14a1f71aca07fc48038036ff93c6c604ce430",
    "contracts::transfer": "83c47dd9ec0d81c52f7b68d5ea72295d577bc33784f4028627c3cce22dc64131",
    "contracts::burn": "b11f54ae7abd2151ad008372930133e7daa3c62437c56c975d77153245f1eef8",
    "factory::new_c_pool": "8baba3f3eed21c472565b002e8b79aa3f657e2767a3e20fbd6268ad4067be113",
}


def _bind(scan, target, endpoint):
    """Bind the complete emitted endpoint module, including all local helpers."""
    from . import typed_codec
    require(target in _PINNED and endpoint.get("codec_translation", {}).get("status") == "conditional",
            "expected conditional Comet codec candidate")
    package, name = target.split("::")
    project = scan["packages"][package]
    attempts = [a for a in project["attempts"] if a["mode"] == "codec" and
                a.get("endpoint") == name and a["status"] == "generated"]
    require(len(attempts) == 1, "expected unique successful Comet codec extraction")
    attempt, = attempts
    artifact = Path(attempt["lean"]).resolve(strict=True)
    require(artifact.name == "Funs.lean" and artifact.parent.name == "EndpointScan" and
            artifact.parent.parent.parent == Path(project["wasm"]["path"]).parent,
            "unexpected Comet codec module path")
    modules = []
    for file in _FILES:
        raw = (artifact.parent / (file + ".lean")).read_bytes()
        require(sha256(raw).hexdigest() == attempt["artifacts"]["EndpointScan/" + file + ".lean"],
                "changed Comet codec module")
        modules.append(raw.decode())
    bindings = dict(zip(_HASHES, map(_hash, modules)))
    require(_pin(endpoint, bindings) == _PINNED[target], "different Comet source, graph or Lean definitions")
    evidence = typed_codec.bind(scan, target, endpoint)
    require(evidence["bindings"]["funs_sha256"] == bindings["funs_sha256"], "different codec bodies")
    bindings.update(evidence["bindings"])
    prelude = _interface(*modules) + evidence["prelude"]
    assumptions = [*evidence["assumptions"],
                   "External SDK and codec operations are universally quantified. The result equation "
                   "does not establish ledger side effects, host behavior or Wasm correspondence.",
                   "Extraction used the recorded ethnum compatibility adjustment."]
    if name == "exit_pool":
        assumptions.append("Aeneas' default comparison dictionary is elaborated explicitly using "
                           "the same partial_cmp and PartialOrd.gt.default operation.")
    return prelude, bindings, assumptions, evidence["conversions"]


def bind(scan, target, endpoint):
    """Expose the same full SDK interface to additional Comet model bridges."""
    return _bind(scan, target, endpoint)[:3]


def with_codec(conversions, statement, proof):
    """Conjoin operation-specific round trips, without weakening the method goal."""
    require(conversions and proof.startswith("by\n"), "need typed codec and tactic proof")
    result, body = statement, proof[3:]
    for row in reversed(conversions):
        typ, function = row["lean_type"], row["function"]
        prefix = ("∀ [host : SDK] (env : soroban_sdk.env.Env) "
                  f"(codec : SrblCodec.Codec {typ} soroban_env_common.val.Val),\n")
        if row["direction"] == "encode":
            law = (f"(∀ x, {function} env x = ok (.Ok (codec.encode x))) →\n"
                   f"∀ x, ∃ raw, {function} env x = ok (.Ok raw) ∧ codec.decode raw = some x")
            tactic = ("intro host env codec encode x\n"
                      "    exact ⟨codec.encode x, encode x, codec.roundtrip x⟩")
        else:
            require(row["direction"] == "decode", "unexpected codec direction")
            law = (f"(∀ raw x, codec.decode raw = some x → {function} env raw = ok (.Ok x)) →\n"
                   f"∀ x, {function} env (codec.encode x) = ok (.Ok x)")
            tactic = "intro host env codec decode x\n    exact decode _ x (codec.roundtrip x)"
        result = f"({prefix}{law}) ∧\n({result})"
        body = "  constructor\n  · " + tactic + "\n  ·\n" + "\n".join("  " + s for s in body.splitlines())
    return result, "by\n" + body


_ENV = "soroban_sdk.env.Env"
_ADDR = "soroban_sdk.address.Address"
_STORE = "soroban_sdk.storage"
_T = "c_pool.storage_types"
_DEBUG = "soroban_env_common.val.ConversionError.Insts.CoreFmtDebug"
_I128 = "(I128.Insts.Soroban_env_commonConvertTryFromValEValErrorClause0_Clause0_Error soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever)"
_UNWRAP = "core.option.Option.Insts.Soroban_sdkUnwrapUnwrapOptimized.unwrap_optimized"
_DECODE_ADDR = _ADDR + ".Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever"
_DECODE_RECORD = _T + ".Record.Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever"
_READ = f"(s : {_STORE}.Storage)"
_PERSIST = f"(p : {_STORE}.Persistent)"
_STORAGE = f"{_ENV}.storage e = ok s"
_P = f"{_STORE}.Storage.persistent s = ok p"
_INSTANCE = f"(inst : {_STORE}.Instance) (lo : Std.U32) (hi : Std.U32)"
_I = [f"{_STORE}.Storage.instance s = ok inst", f"{_T}.SHARED_LIFETIME_THRESHOLD = ok lo",
      f"{_T}.SHARED_BUMP_AMOUNT = ok hi", f"{_STORE}.Instance.extend_ttl inst lo hi = ok ()"]


def _into(typ):
    inst = "soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever"
    return (f"(soroban_sdk.env.IntoVal.Blanket {inst} (soroban_sdk.env.FromVal.Blanket {inst} "
            f"soroban_env_common.val.Val.Insts.Soroban_env_commonConvertTryFromValEnv{typ}ConversionErrorNever))")


def _result(variables, premises, conclusion, unfolds, coverage, *, extra=""):
    goal = f"∀ [host : SDK] (e : {_ENV}) {variables},\n" + " →\n".join([*premises, conclusion])
    names = re.findall(r"\((\w+) :", variables)
    hypotheses = [f"h{i}" for i in range(len(premises))]
    intro = " ".join(["host", "e", *names, *hypotheses])
    rules = ", ".join(["bind_ok", *unfolds, *hypotheses])
    zeros = [h for h, eq in zip(hypotheses, premises) if "CometCodec.zero" in eq]
    prepare = ("\n  simp only [CometCodec.zero, CometCodec.zero32] at " + " ".join(zeros)) if zeros else ""
    return goal, f"by\n  intro {intro}{prepare}\n  simp only [{rules}]" + extra, coverage


def _balance(root):
    key = f"({_T}.DataKeyToken.Balance addr)"
    return _result(
        f"{_READ} {_INSTANCE} {_PERSIST} (addr : {_ADDR}) (entry : Option Std.I128) "
        "(low : Std.U32) (high : Std.U32)",
        [_STORAGE, *_I, _P,
         f"{_STORE}.Persistent.get soroban_env_common.error.Error.Insts.CoreFmtDebug "
         f"{_into('DataKeyToken')} {_I128} p {key} = ok entry",
         f"{_T}.BALANCE_LIFETIME_THRESHOLD = ok low", f"{_T}.BALANCE_BUMP_AMOUNT = ok high"],
        f"{root} e addr = Option.elim entry (ok CometCodec.zero) (fun v => do\n"
        f"  {_STORE}.Persistent.extend_ttl {_into('DataKeyToken')} p {key} low high\n  ok v)",
        [root, "c_pool.balance.read_balance", "CometCodec.zero"],
        "After instance TTL extension, an absent LP balance yields zero. A present entry runs "
        "the balance TTL operation and returns the stored amount if that operation succeeds.",
        extra="\n  cases entry <;> rfl")


def _allowance(root):
    key = f"({_T}.DataKeyToken.Allowance {{ «from» := owner, spender := spender }})"
    return _result(
        f"{_READ} {_INSTANCE} (tmp : {_STORE}.Temporary) (owner : {_ADDR}) (spender : {_ADDR}) "
        f"(entry : Option {_T}.AllowanceValue) (ledger : soroban_sdk.ledger.Ledger) (now : Std.U32)",
        [_STORAGE, *_I, f"{_STORE}.Storage.temporary s = ok tmp",
         f"{_STORE}.Temporary.get {_DEBUG} {_into('DataKeyToken')} "
         f"{_T}.AllowanceValue.Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever "
         f"tmp {key} = ok entry", f"{_ENV}.ledger e = ok ledger", "soroban_sdk.ledger.Ledger.sequence ledger = ok now"],
        f"{root} e owner spender = ok (Option.elim entry CometCodec.zero (fun v => "
        "if v.expiration_ledger < now then CometCodec.zero else v.amount))",
        [root, "c_pool.allowance.read_allowance", "CometCodec.zero"],
        "After instance TTL extension, an absent or strictly expired allowance returns zero. "
        "An entry still valid at the current ledger returns its amount.",
        extra="\n  cases entry with\n  | none => simp only [Option.elim, bind_ok]\n  | some value =>\n"
              "    by_cases h : value.expiration_ledger < now <;> "
              "simp only [Option.elim, bind_ok, h, h7, h8, if_true, if_false]")


def _records(root, field):
    key = f"{_T}.DataKey.AllRecordData"
    map_traits = f"{_into('Address')} {_DECODE_ADDR} {_into('Record')} {_DECODE_RECORD}"
    decoder = f"(soroban_sdk.map.Map.Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever {map_traits})"
    get = f"soroban_sdk.map.Map.get {map_traits} records"
    variables = (f"{_READ} {_PERSIST} (lo : Std.U32) (hi : Std.U32) "
                 f"(records : soroban_sdk.map.Map {_ADDR} {_T}.Record) "
                 f"(token : {_ADDR}) (value : {_T}.Record)")
    premises = [_STORAGE, _P, f"{_T}.SHARED_LIFETIME_THRESHOLD = ok lo",
                f"{_T}.SHARED_BUMP_AMOUNT = ok hi",
                f"{_STORE}.Persistent.extend_ttl {_into('DataKey')} p {key} lo hi = ok ()",
                f"{_STORE}.Persistent.get {_DEBUG} {_into('DataKey')} {decoder} p {key} = ok (some records)",
                f"{_UNWRAP} (some records) = ok records", f"{get} token = ok (some value)",
                f"{_UNWRAP} (some value) = ok value"]
    unfolds = [root, "c_pool.metadata.read_record"]
    if field == "spot":
        return _result(
            variables + f" (other : {_ADDR}) (outValue : {_T}.Record) (fee : Std.I128)",
            [*premises, f"{get} other = ok (some outValue)", f"{_UNWRAP} (some outValue) = ok outValue",
             "c_pool.metadata.read_swap_fee e = ok fee"],
            f"{root} e token other = c_math.calc_spot_price value outValue fee",
            [*unfolds, "c_pool.call_logic.getter.execute_get_spot_price"],
            "Given two successful map lookups and a fee read, the price call returns the result "
            "of the extracted fixed-point helper on the two records in input order and that fee.")
    return _result(variables, premises, f"{root} e token = ok value.{field}", unfolds,
                   f"After the shared TTL operation and successful record lookups, "
                   f"the result is exactly the selected token's {field}.")


def _token_write(root, operation):
    clone = f"{_ADDR}.Insts.CoreCloneClone.clone"
    variables = (f"{_READ} {_INSTANCE} (owner : {_ADDR}) (amount : Std.I128) "
                 "(tu : soroban_token_sdk.TokenUtils) (events : soroban_token_sdk.event.Events)")
    guards = [_STORAGE, *_I, f"{_ADDR}.require_auth owner = ok ()",
              "¬ amount < CometCodec.zero", f"{clone} owner = ok owner",
              "soroban_token_sdk.TokenUtils.new e = ok tu",
              "soroban_token_sdk.TokenUtils.events tu = ok events"]
    unfolds = [root, "c_pool.token_utility.check_nonnegative_amount", "CometCodec.zero", "if_false"]
    if operation == "approve":
        return _result(
            variables + f" (spender : {_ADDR}) (expiry : Std.U32) (ledger : soroban_sdk.ledger.Ledger) (now : Std.U32)",
            [*guards, f"{clone} spender = ok spender", "amount > CometCodec.zero",
             f"{_ENV}.ledger e = ok ledger", "soroban_sdk.ledger.Ledger.sequence ledger = ok now",
             "¬ expiry < now"],
            f"{root} e owner spender amount expiry = (do\n  (do\n"
            f"    let tmp ← {_STORE}.Storage.temporary s\n"
            f"    let key ← {_T}.DataKeyToken.Insts.CoreCloneClone.clone "
            f"({_T}.DataKeyToken.Allowance {{ «from» := owner, spender := spender }})\n"
            f"    {_STORE}.Temporary.set {_into('DataKeyToken')} {_into('AllowanceValue')} "
            "tmp key { amount := amount, expiration_ledger := expiry }\n"
            "    let diff ← lift (U32.checked_sub expiry now)\n"
            "    let ttl ← core.option.Option.unwrap diff\n"
            f"    let tmp2 ← {_STORE}.Storage.temporary s\n"
            f"    {_STORE}.Temporary.extend_ttl {_into('DataKeyToken')} tmp2 "
            f"({_T}.DataKeyToken.Allowance {{ «from» := owner, spender := spender }}) ttl ttl)\n"
            "  soroban_token_sdk.event.Events.approve events owner spender amount expiry)",
            [*unfolds, "c_pool.allowance.write_allowance", "if_true"],
            "For an authorized positive approval with a valid expiry, the result sequences the "
            "temporary allowance write, a TTL request for expiry minus the current ledger and the approval event.")
    variables += " (before : Std.I128) (debited : Std.I128)"
    guards.extend(["c_pool.balance.read_balance e owner = ok before", "before >= amount",
                   "before - amount = ok debited"])
    unfolds.extend(["c_pool.balance.spend_balance", "if_true"])
    if operation == "transfer":
        return _result(
            variables + f" (recipient : {_ADDR}) (original : Std.I128) (credited : Std.I128)",
            [*guards, f"{clone} recipient = ok recipient",
             "c_pool.balance.read_balance e recipient = ok original", "original + amount = ok credited"],
            f"{root} e owner recipient amount = (do\n"
            "  c_pool.balance.write_balance e owner debited\n"
            "  c_pool.balance.write_balance e recipient credited\n"
            "  soroban_token_sdk.event.Events.transfer events owner recipient amount)",
            [*unfolds, "c_pool.balance.receive_balance"],
            "Given authorized nonnegative transfer, sufficient balance and successful arithmetic, "
            "the result sequences the extracted debit, credit and transfer event. No post-state is asserted.")
    return _result(
        variables + " (supply : Std.I128) (remaining : Std.I128)",
        [*guards, "c_pool.metadata.get_total_shares e = ok supply", "supply - amount = ok remaining"],
        f"{root} e owner amount = (do\n"
        "  c_pool.balance.write_balance e owner debited\n"
        "  soroban_token_sdk.event.Events.burn events owner amount\n"
        "  c_pool.metadata.put_total_shares e remaining)",
        unfolds,
        "Given authorization, sufficient balance, a nonnegative amount and successful arithmetic, "
        "the result sequences the extracted debit, burn event and reduced total shares write.")


def _exit_pool(root):
    return _result(
        f"{_READ} {_INSTANCE} (owner : {_ADDR}) (amount : Std.I128) "
        "(minima : soroban_sdk.vec.Vec Std.I128) (supply : Std.I128) (zero : soroban_sdk.num.I256) "
        "(ratio : soroban_sdk.num.I256) (tokens : soroban_sdk.vec.Vec soroban_sdk.address.Address) "
        f"(records : soroban_sdk.map.Map {_ADDR} {_T}.Record) (count : Std.U32)",
        [_STORAGE, *_I, f"{_ADDR}.require_auth owner = ok ()", "amount > CometCodec.zero",
         "c_pool.metadata.get_total_shares e = ok supply",
         "soroban_sdk.num.I256.from_i32 e CometCodec.zero32 = ok zero",
         "c_math.calc_exit_ratio e supply amount = ok ratio",
         "core.cmp.PartialOrd.gt.trait_default soroban_sdk.num.I256.Insts.CoreCmpPartialOrdI256 ratio zero = ok true",
         "c_pool.metadata.read_tokens e = ok tokens", "c_pool.metadata.read_record e = ok records",
         "soroban_sdk.vec.Vec.len tokens = ok count"],
        f"{root} e amount minima owner = (do\n"
        "  c_pool.token_utility.pull_shares e owner amount\n"
        "  c_pool.token_utility.burn_shares e amount\n"
        "  let next ← c_pool.call_logic.pool.execute_exit_pool_loop "
        "{ start := CometCodec.zeroU32, «end» := count } e minima owner ratio tokens records\n"
        "  c_pool.metadata.write_record e next)",
        [root, "c_pool.call_logic.pool.execute_exit_pool", "CometCodec.zero", "CometCodec.zero32",
         "CometCodec.zeroU32", "if_true"],
        "For an authorized positive exit with a positive ratio, the method result sequences pulling and "
        "burning the requested shares, the extracted loop over the token range, and storing its returned records.")


_BUILDERS = {
    "get_balance": (_records, "balance"),
    "get_normalized_weight": (_records, "weight"),
    "get_spot_price": (_records, "spot"),
    "allowance": (_allowance,),
    "balance": (_balance,),
    "approve": (_token_write, "approve"),
    "transfer": (_token_write, "transfer"),
    "burn": (_token_write, "burn"),
    "exit_pool": (_exit_pool,),
}


def candidates(scan, target, record, endpoint):
    """Only conditional equations. The codec premises stay explicit in Lean."""
    package, name = target.split("::")
    if package != "contracts" or name not in _BUILDERS or not endpoint.get("codec_translation"):
        return []
    require(record["entrypoints"] == [target], "different Comet record")
    prelude, bindings, assumptions, conversions = _bind(scan, target, endpoint)
    root = endpoint["codec_translation"]["lean"]
    builder, *args = _BUILDERS[name]
    statement, proof, coverage = builder(root, *args)
    statement, proof = with_codec(conversions, statement, proof)
    bindings["prelude_sha256"] = _hash(prelude)
    if name in ("balance", "allowance", "get_normalized_weight"):
        from . import reviewed_claims
        for model in reviewed_claims.models(record, endpoint):
            fields = {k: model[k] for k in ("statement", "assumptions", "scope", "coverage", "bindings")}
            bindings["frozen_model_sha256"] = reviewed_claims.freeze(record, endpoint, **fields)["sha256"]
    return [dict(name="CometCodec." + name, prelude=prelude, statement=statement, proof=proof,
                 coverage=coverage, assumptions=assumptions, scope="conditional", bindings=bindings)]
