"""Checked Comet projections across the conditional Aeneas boundary.

Each theorem conjoins the exact, separately frozen model proposition with
a fact about a particular generated method that uses the model function.
The SDK operations are quantified parameters, not verified host code.
"""
from pathlib import Path
from textwrap import indent

from . import comet_codec, reviewed_claims, unit_recovery
from . import diverging_calls
from .execution import digest, require

_PREFIX = """theorem fromBind {α β : Type} {x : Result α} {f : α → Result β} {v : β} :
    (Aeneas.Std.bind x f) = ok v ↔ ∃ a, x = ok a ∧ f a = ok v := by
  cases x <;> simp [Result.ok_injective.eq_iff]

abbrev Width32 : Std.Usize := 32#usize
abbrev WasmHash := soroban_sdk.bytes.BytesN 32#usize"""

_INIT = """∀ [host : SDK] (e : soroban_sdk.env.Env) (v : WasmHash)
    (s : soroban_sdk.storage.Storage) (i : soroban_sdk.storage.Instance) (old : Option WasmHash),
    soroban_sdk.env.Env.storage e = ok s →
    soroban_sdk.storage.Storage.instance s = ok i →
    soroban_sdk.storage.Instance.has (soroban_sdk.env.IntoVal.Blanket
      soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever (soroban_sdk.env.FromVal.Blanket
      soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever
      soroban_env_common.val.Val.Insts.Soroban_env_commonConvertTryFromValEnvDataKeyFactoryConversionErrorNever))
      i DataKeyFactory.WasmHash = ok old.isSome →
    (Factory.init e v = ok () ↔
      (insertFresh old v).1 = true ∧
      soroban_sdk.storage.Instance.set (soroban_sdk.env.IntoVal.Blanket
      soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever (soroban_sdk.env.FromVal.Blanket
      soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever
      soroban_env_common.val.Val.Insts.Soroban_env_commonConvertTryFromValEnvDataKeyFactoryConversionErrorNever))
      (soroban_sdk.env.IntoVal.Blanket soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever
      (soroban_sdk.env.FromVal.Blanket soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever
      (soroban_env_common.val.Val.Insts.Soroban_env_commonConvertTryFromValEnvBytesNConversionErrorNever
      Width32))) i DataKeyFactory.WasmHash v = ok ())"""

_INIT_PROOF = """by
  intro host e v s i old hs hi hh
  cases old <;> simp only [Factory.init, call_logic.factory.execute_init, bind_ok, hs, hi, hh, insertFresh, Option.isSome]
  · simp
  · simp [fromBind]"""

_POOL = """∀ [host : SDK] (e : soroban_sdk.env.Env) (salt : WasmHash)
  (controller id : soroban_sdk.address.Address)
  (tokens : soroban_sdk.vec.Vec soroban_sdk.address.Address)
  (weights balances : soroban_sdk.vec.Vec Std.I128) (swap_fee : Std.I128)
  (key : soroban_sdk.address.Address → Nat) (reg : Nat → Bool),
  (∀ a, soroban_sdk.address.Address.Insts.CoreCloneClone.clone a = ok a) →
  Factory.new_c_pool e salt controller tokens weights balances swap_fee = ok id →
  soroban_sdk.address.Address.require_auth controller = ok () ∧
  ∃ (p : soroban_sdk.storage.Persistent) (e1 : soroban_sdk.events.Events)
    (s5 s6 : soroban_sdk.symbol.Symbol),
    soroban_sdk.storage.Persistent.set (soroban_sdk.env.IntoVal.Blanket
      soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever (soroban_sdk.env.FromVal.Blanket
      soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever
      soroban_env_common.val.Val.Insts.Soroban_env_commonConvertTryFromValEnvDataKeyFactoryConversionErrorNever))
      (soroban_sdk.env.IntoVal.Blanket soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever
      (soroban_sdk.env.FromVal.Blanket soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever
      (soroban_env_common.val.Val.Insts.Soroban_env_commonConvertTryFromValEBoolConversionErrorClause0_Clause0_Error
      soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever))) p (DataKeyFactory.IsCpool id) ((registerPool
      reg (key controller) (key id)).1 (key id)) = ok () ∧
    soroban_sdk.events.Events.publish (Pair.Insts.Soroban_sdkEventsTopicsNever
      (soroban_sdk.env.IntoVal.Blanket soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever
      (soroban_sdk.env.FromVal.Blanket soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever
      soroban_env_common.val.Val.Insts.Soroban_env_commonConvertTryFromValEnvSymbolConversionErrorNever))
      (soroban_sdk.env.IntoVal.Blanket soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever
      (soroban_sdk.env.FromVal.Blanket soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever
      soroban_env_common.val.Val.Insts.Soroban_env_commonConvertTryFromValEnvSymbolConversionErrorNever)))
      (soroban_sdk.env.IntoVal.Blanket soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever
      (soroban_sdk.env.FromVal.Blanket soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever
      soroban_env_common.val.Val.Insts.Soroban_env_commonConvertTryFromValEnvNewPoolEventConversionErrorNever))
      e1 (s5, s6) { caller := controller, pool := id } = ok () ∧
    (registerPool reg (key controller) (key id)).2 = (key controller, key id)"""

_POOL_PROOF = """by
  intro host e salt controller id tokens weights balances swap_fee key reg hc h
  simp only [Factory.new_c_pool, call_logic.factory.execute_new_c_pool, fromBind] at h
  obtain ⟨u0, hauth, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _⟩, _, h⟩ := h
  have h := fromBind.mp h
  simp only [fromBind, hc, Result.ok_injective.eq_iff] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, pool, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      clone, hc0, p, _, u, hset, _, _, _, _, _, _, _, _, ev, _, x, _, y, _, u1, hpub, hid⟩ := h
  subst clone
  subst id
  exact ⟨hauth, p, ev, x, y, by simpa [registerPool] using hset, hpub, rfl⟩"""

_SPOT_PRELUDE = """def observed (a : Std.I128) : Nat := a.val.toNat
def DivObservation [SDK] (x y scale q : Std.I128) : Prop :=
  I128.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint.fixed_div_floor x y scale = ok (some q) ∧
  observed q = observed x * observed scale / observed y"""

_SPOT = """∀ [host : SDK] (e : soroban_sdk.env.Env) (k l : soroban_sdk.address.Address)
    (t : soroban_sdk.map.Map soroban_sdk.address.Address c_pool.storage_types.Record)
    (a b : c_pool.storage_types.Record) (scale x y ratio result : Std.I128),
    c_pool.metadata.read_record e = ok t →
    soroban_sdk.map.Map.get (soroban_sdk.env.IntoVal.Blanket
      soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever (soroban_sdk.env.FromVal.Blanket
      soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever
      soroban_env_common.val.Val.Insts.Soroban_env_commonConvertTryFromValEnvAddressConversionErrorNever))
      soroban_sdk.address.Address.Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever
      (soroban_sdk.env.IntoVal.Blanket soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever
      (soroban_sdk.env.FromVal.Blanket soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever
      soroban_env_common.val.Val.Insts.Soroban_env_commonConvertTryFromValEnvRecordConversionErrorNever))
      c_pool.storage_types.Record.Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever t k = ok
      (some a) →
    soroban_sdk.map.Map.get (soroban_sdk.env.IntoVal.Blanket
      soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever (soroban_sdk.env.FromVal.Blanket
      soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever
      soroban_env_common.val.Val.Insts.Soroban_env_commonConvertTryFromValEnvAddressConversionErrorNever))
      soroban_sdk.address.Address.Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever
      (soroban_sdk.env.IntoVal.Blanket soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever
      (soroban_sdk.env.FromVal.Blanket soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever
      soroban_env_common.val.Val.Insts.Soroban_env_commonConvertTryFromValEnvRecordConversionErrorNever))
      c_pool.storage_types.Record.Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever t l = ok
      (some b) →
    (∀ v : c_pool.storage_types.Record, core.option.Option.Insts.Soroban_sdkUnwrapUnwrapOptimized.unwrap_optimized (some v) = ok v) →
    (∀ v : Std.I128, core.option.Option.Insts.Soroban_sdkUnwrapUnwrapOptimized.unwrap_optimized (some v) = ok v) →
    c_consts.STROOP = ok scale →
    (scale - CometCodec.zero : Result Std.I128) = ok scale →
    0 < observed scale → 0 < observed a.weight → 0 < observed b.weight → 0 < observed y →
    DivObservation a.balance a.weight scale x →
    DivObservation b.balance b.weight scale y →
    DivObservation x y scale ratio →
    DivObservation ratio scale scale result →
    c_pool.comet.CometPoolContract.get_spot_price_sans_fee e k l = ok result ∧
    observed result = spot (observed a.balance) (observed b.balance)
        (observed a.weight) (observed b.weight) (observed scale) ∧
    observed result = observed ratio"""

_SPOT_PROOF = """by
  intro host e k l t a b scale x y ratio result ht ha hb hur hui hs hz hpos _ _ _ dx dy dr dv
  constructor
  · simp only [c_pool.comet.CometPoolContract.get_spot_price_sans_fee,
      c_pool.call_logic.getter.execute_get_spot_price_sans_fee, c_math.calc_spot_price, bind_ok,
      ht, ha, hb, hur, hui, hs, dx.1, dy.1, dr.1, dv.1, CometCodec.zero] at hz ⊢
    rw [hz]
    simp only [bind_ok, dv.1, hui]
  · constructor
    · unfold spot
      rw [dv.2, dr.2, dx.2, dy.2]
    · rw [dv.2, Nat.mul_div_cancel _ hpos]"""

_SWAP = """∀ [host : SDK] (e : soroban_sdk.env.Env) (tkIn tkOut user : soroban_sdk.address.Address)
    (outAmt maxIn cap paid price : Std.I128),
    c_pool.comet.CometPoolContract.swap_exact_amount_out e tkIn maxIn tkOut outAmt cap user =
      ok (paid, price) →
    SrblProjection.swap outAmt.val maxIn.val cap.val paid.val price.val = some (paid.val, price.val)"""

_SWAP_PROOF = """by
  intro host e tkIn tkOut user outAmt maxIn cap paid price h
  simp only [c_pool.comet.CometPoolContract.swap_exact_amount_out,
     c_pool.call_logic.pool.execute_swap_exact_amount_out, fromBind, ite_eq_iff,
     fail_not_ok, and_false, exists_false, or_false, false_or, Result.ok_injective.eq_iff] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hout, hin, hcap, h⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, x, _, hx, hmax, h⟩ := h
  obtain ⟨_, _, _, _, _, _, _, y, _, _, hprice, h⟩ := h
  obtain ⟨_, _, _, _, _, h⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, heq⟩ := h
  cases heq
  have ha : 0 < outAmt.val := hout
  have hb : 0 < maxIn.val := hin
  have hc : 0 ≤ cap.val := hcap
  have hd : 0 < paid.val := hx
  have he : paid.val ≤ maxIn.val := hmax
  have hf : price.val ≤ cap.val := hprice
  simp [SrblProjection.swap, ha, hb, hc, hd, he, hf]"""

_TEMPLATES = {
    "contracts::swap_exact_amount_out": (_PREFIX.split("abbrev Width32")[0], _SWAP, _SWAP_PROOF,
        "Every successful exact-output swap satisfies the model guards at the actual returned "
        "input amount and post-swap price, including positivity, maximum input and price cap."),
    "factory::init": (_PREFIX, _INIT, _INIT_PROOF,
        "Given the actual instance lookup, initialization succeeds exactly when insertFresh accepts "
        "and the SDK stores the wasm hash successfully. An occupied key cannot yield success."),
    "factory::new_c_pool": (_PREFIX, _POOL, _POOL_PROOF,
        "A successful call requires controller authorization and successful SDK calls to set "
        "the membership value from registerPool and publish its controller and returned pool."),
    "contracts::get_spot_price_sans_fee": (_SPOT_PRELUDE, _SPOT, _SPOT_PROOF,
        "After record lookup, successful nonnegative fixed-point division and unwrapping yield "
        "the model spot price with a zero-fee factor of one."),
}


def _initialization(scan, endpoint):
    """Use the unshimmed method and execute_init, with a checked terminal panic normalization."""
    project = scan["packages"]["factory"]
    attempts = [a for a in project["attempts"] if a.get("mode") == "native" and a.get("endpoint") == "init"]
    require(len(attempts) == 1, "expected unique factory init extraction")
    attempt, = attempts
    argv = attempt["flags"]["charon"]
    path = Path(argv[argv.index("--dest-file") + 1]).resolve(strict=True)
    require(path.parent.parent == Path(project["wasm"]["path"]).parent and path.name == "contract.llbc"
            and endpoint["translation"] == "adapter_required" and attempt["status"] == "failed"
            and "--opaque" not in argv, "unrecognized factory init extraction")
    pin = attempt["artifacts"]["contract.llbc"]
    require(pin == digest(path), "changed factory init LLBC")
    diverging_calls.recorded(path)
    modules, bindings = unit_recovery.generate(path, pin)
    require(bindings["modules_sha256"] == "baf44592fe9090ae6c235949b5f29273f06f07fdabbf98d15c166ec679e8eaf7"
            and bindings["funs_sha256"] == "f81e17fb87ae0b10f6413234c320372451e65e022977d3ff3055b3e0f462557c"
            and "def call_logic.factory.execute_init" in modules["Funs.lean"],
            "unrecognized regenerated factory init")
    return unit_recovery._interface(modules), bindings, [
        "Aeneas regeneration adds a panic terminator after the SDK panic call returning Never. "
        "This normalization is conditional. The original LLBC and transformation hashes are pinned.",
        "Initialization assumes a successful lookup of the instance slot. The theorem characterizes "
        "return status, not physical rollback or production host effects.",
        "The external FnOnce type uses parenthesized callback arguments. The extraction uses the "
        "recorded ethnum compatibility adjustment."]


def _conjoin(left, left_proof, right, right_proof):
    def branch(proof):
        require(proof.startswith("by"), "expected local proof")
        return "  ·\n" + indent(proof[2:].strip("\n") if proof.startswith("by\n") else
                               "  " + proof[2:].strip(), "  ")
    return (f"({left}) ∧\n({right})", "by\n  constructor\n" + branch(left_proof) + "\n" + branch(right_proof))


_LOOKUPS = {"contracts::balance", "contracts::allowance", "contracts::get_normalized_weight"}


def _lookup(target, root):
    """Reuse the generator's exact SDK hypotheses and prove a new model connection."""
    name = target.split("::")[-1]
    method = "contracts.c_pool.comet.CometPoolContract."
    if name in ("balance", "allowance"):
        method += "Insts.Soroban_sdkTokenTokenInterface."
    require(target in _LOOKUPS and root == method + name, "different Comet lookup root")
    build, *args = comet_codec._BUILDERS[name]
    goal, tactic, _ = build(root, *args)
    external, _ = goal.rsplit(" →\n", 1)
    theorem = f"theorem CometBridge.lookupEq : ({goal}) := {tactic}\n"
    if name == "balance":
        statement = f"""{external} →
    ∀ (cells : Nat → Option Int) (key : Nat),
    cells key = entry.map (fun v => v.val) →
    soroban_sdk.storage.Persistent.extend_ttl {comet_codec._into("DataKeyToken")}
        p (c_pool.storage_types.DataKeyToken.Balance addr) low high = ok () →
    ∃ v, {root} e addr = ok v ∧ v.val = (SrblProjection.balance cells key).1"""
        proof = """by
  intro host e s inst lo hi p addr entry low high h0 h1 h2 h3 h4 h5 h6 h7 h8 cells key lookup ttl
  rw [CometBridge.lookupEq e s inst lo hi p addr entry low high h0 h1 h2 h3 h4 h5 h6 h7 h8]
  unfold SrblProjection.balance
  rw [lookup]
  cases entry with
  | none => exact ⟨CometCodec.zero, rfl, rfl⟩
  | some value =>
    refine ⟨value, ?_, rfl⟩
    simp only [Option.elim, ttl, bind_ok]"""
        coverage = "The successful extracted SDK balance read agrees with the model's zero-default amount."
    elif name == "allowance":
        statement = f"""{external} →
    ∃ v, {root} e owner spender = ok v ∧ v.val =
      SrblProjection.allowance now.val (entry.map (fun a => (a.amount.val, a.expiration_ledger.val)))"""
        proof = """by
  intro host e s inst lo hi tmp owner spender entry ledger now h0 h1 h2 h3 h4 h5 h6 h7 h8
  rw [CometBridge.lookupEq e s inst lo hi tmp owner spender entry ledger now h0 h1 h2 h3 h4 h5 h6 h7 h8]
  cases entry with
  | none => exact ⟨CometCodec.zero, rfl, rfl⟩
  | some a =>
    simp only [Option.elim, Option.map, SrblProjection.allowance]
    by_cases h : a.expiration_ledger < now
    · have h' : a.expiration_ledger.val < now.val := h
      rw [if_pos h, if_pos h']
      exact ⟨CometCodec.zero, rfl, rfl⟩
    · have h' : ¬ a.expiration_ledger.val < now.val := h
      rw [if_neg h, if_neg h']
      exact ⟨a.amount, rfl, rfl⟩"""
        coverage = "The extracted allowance return agrees with the model at absent, expired and live entries."
    else:
        statement = f"""{external} →
    ∀ (cells : Nat → Option (Int × Int)) (key : Nat),
    cells key = some (value.balance.val, value.weight.val) →
    ∃ v, {root} e token = ok v ∧ SrblProjection.weight (some cells) key = some v.val"""
        proof = """by
  intro host e s p lo hi records token value h0 h1 h2 h3 h4 h5 h6 h7 h8 cells key lookup
  rw [CometBridge.lookupEq e s p lo hi records token value h0 h1 h2 h3 h4 h5 h6 h7 h8]
  exact ⟨value.weight, rfl, by simp [SrblProjection.weight, lookup]⟩"""
        coverage = "A successful extracted record read returns the same weight as the model at the token key."
    return theorem, statement, proof, coverage


def candidates(scan, target, record, endpoint):
    if (target not in _TEMPLATES and target not in _LOOKUPS) or record.get("entrypoints") != [target]:
        return []
    models = reviewed_claims.models(record, endpoint)
    if not models:
        return []
    model, = models
    frozen = reviewed_claims.freeze(record, endpoint, **{k: model[k] for k in
        ("statement", "scope", "assumptions", "coverage", "bindings")})
    if target in _LOOKUPS:
        extension, statement, proof, coverage = _lookup(target, endpoint["codec_translation"]["lean"])
    else:
        extension, statement, proof, coverage = _TEMPLATES[target]
    if target == "factory::init":
        prelude, bindings, assumptions = _initialization(scan, endpoint)
    elif target == "contracts::swap_exact_amount_out":
        from . import comet_helpers
        modules, bindings = comet_helpers._bind(scan, "swap_exact_amount_out", endpoint)
        prelude = comet_helpers._interface(modules)
        assumptions = [
            "The original panic calls are retained with a conditional LLBC panic successor after "
            "each terminal diverging call. Extraction uses the recorded ethnum compatibility patch.",
            "SDK operations and conversions are abstract parameters. The theorem covers successful "
            "returns, not existence of a successful path, ledger effects or deployed Wasm behavior.",
            "Default comparison dictionary projections use the extracted partial comparison."]
    else:
        prelude, bindings, assumptions, conversions = comet_codec._bind(scan, target, endpoint)
        statement, proof = comet_codec.with_codec(conversions, statement, proof)
        if target == "factory::new_c_pool":
            assumptions.append("Cloning an address preserves it. A successful SDK call does not establish "
                               "that its effect persists in a production ledger.")
        elif target not in _LOOKUPS:
            assumptions.append("Decoded records are available and external division results obey natural "
                               "floor division at a positive scale. The statement specifies nonnegative magnitudes.")
    prelude += "\n" + model["prelude"] + "\n" + extension + "\n"
    statement, proof = _conjoin(model["statement"], model["proof"], statement, proof)
    bindings.update(frozen_model_sha256=frozen["sha256"], prelude_sha256=comet_codec._hash(prelude))
    return [dict(name="CometBridge.check_" + target.split("::")[-1], scope="conditional", statement=statement,
                 proof=proof, coverage=coverage, prelude=prelude, bindings=bindings, assumptions=assumptions)]
