"""Conditional Blend proofs over regenerated endpoint and local helper bodies.

The failed codec attempt already contains the full local helper graph. Add
only a terminal, unreachable panic after diverging SDK calls and run Aeneas
again without writing to the original attempt. Never claim native credit.
"""
from pathlib import Path

from . import reviewed_claims, unit_recovery
from . import diverging_calls
from .blend_proofs import _FILES, _hash, _interface
from .evidence import fingerprint
from .execution import digest, require
from .pipeline import read


# ABI, source location, local closure and exact original Charon bytes.
_PINS = {
    "pool::__constructor": "3d7287501754e4bc8b5c5d7fc0d99731d09eb3b506aab32ad9538627d630ccf8",
    "pool::queue_set_reserve": "7c5a143f13c7d6c65f06f74b8ec9c246491b1125a4baf453850dacc21b3c2690",
    "pool::get_reserve": "97d8dfacdddfb4d306181929256c45393923f8db217811d22e717610ce93ec64",
    "pool::del_auction": "fe0a416195b0cc7e534ab4d1b81550ee3439e1d596f73aa7af7ee3e1c888ddf6",
    "pool::gulp": "c9a093c57dd0a77298fef0e896672baed87cd2f5ae3baefc2ed8202667ecbb4d",
}

# Reviewed full Lean modules after nominal SDK interfaces and hygienic elaboration.
_PRELUDES = {
    "pool::__constructor": "69e3ae7cf7ef9550f445225d0c0c03898512340e746e5d31b586452ba790a0c6",
    "pool::queue_set_reserve": "ddc201c3a9671234f3cc8b44914195399bde6ab47c70aafe94413ed643a511ac",
    "pool::get_reserve": "d9b6105237716696c0951df80bc63c45ef015b33424c40da6d9398dacc31679a",
    "pool::del_auction": "8bcd72f01c6ba17c33c17ae5168a5a002ddb3d6609bb06431a58f2423161174b",
    "pool::gulp": "93a4d628aa5d012eda366c25940dbfc3cd6faf908508bd7181de3bd54ff6964d",
}

_COVERAGE = {
    "pool::__constructor": "With admin authorization, a successful oracle clone and defined scalar arithmetic, "
        "negative minimum collateral leads to the invalid-configuration panic result.",
    "pool::queue_set_reserve": "An authorized attempt to queue a reserve with an existing entry yields "
        "the BadRequest panic result before the metadata and scheduling path.",
    "pool::get_reserve": "At the recorded timestamp the returned reserve contains the same asset, "
        "configuration and data, with the successful decimal-power result as its scalar.",
    "pool::del_auction": "Given successful reads of a present auction and a valid block plus 500 at or "
        "before the current sequence, the result sequences deletion and the deletion event.",
    "pool::gulp": "Given successful reads and checked balance arithmetic, the result sequences the "
        "reserve credit update only for positive surplus and the gulp event with the nonnegative amount.",
}

# Closed templates. The statement and tactic have no provider-controlled fragments.
_LEAN = {
    "pool::__constructor": ("Blend.initialize", """open pool
def Blend.two : Std.U32 := 2#u32
""", """∀ [host : SDK] (e : soroban_sdk.env.Env)
  (admin oracle backstop token : soroban_sdk.address.Address) (n : soroban_sdk.string.String)
  (rate positions scale bound : Std.U32) (collateral : Std.I128),
  soroban_sdk.address.Address.require_auth admin = ok () →
  soroban_sdk.address.Address.Insts.CoreCloneClone.clone oracle = ok oracle →
  lift (IScalar.hcast .U32 constants.SCALAR_7) = ok scale →
  Blend.two * constants.MAX_RESERVES = ok bound →
  soroban_sdk.env.Env.panic_with_error (core.convert.IntoFrom
    soroban_env_common.error.Error.Insts.CoreConvertFromPoolError) e
    errors.PoolError.InvalidPoolConfigArgs = fail panic →
  collateral < Blend.zero →
  contract.PoolContract.__constructor e admin n oracle rate positions collateral backstop token = fail panic""", """by
  intro host e admin oracle backstop token n rate positions scale bound collateral auth clone cast maxpos panicerr neg
  unfold Blend.two at maxpos
  unfold Blend.zero at neg
  simp only [contract.PoolContract.__constructor, pool.config.execute_initialize,
    pool.config.require_valid_pool_config, auth, clone, cast, bind_ok, neg, if_true, panicerr, maxpos]
  split_ifs <;> simp only [maxpos, panicerr, bind_fail, bind_ok, neg, if_true] <;> split_ifs <;> rfl
"""),
    "pool::queue_set_reserve": ("Blend.queued", """open pool
""", """∀ [host : SDK] (e : soroban_sdk.env.Env) (asset admin : soroban_sdk.address.Address)
  (metadata : storage.ReserveConfig),
  storage.extend_instance e = ok () →
  storage.get_admin e = ok admin →
  soroban_sdk.address.Address.require_auth admin = ok () →
  storage.has_queued_reserve_set e asset = ok true →
  soroban_sdk.env.Env.panic_with_error (core.convert.IntoFrom
    soroban_env_common.error.Error.Insts.CoreConvertFromPoolError) e
    errors.PoolError.BadRequest = fail panic →
  contract.PoolContract.Insts.PoolContractPool.queue_set_reserve e asset metadata = fail panic""", """by
  intro host e asset admin metadata extend read auth queued panicerr
  simp only [contract.PoolContract.Insts.PoolContractPool.queue_set_reserve,
    pool.config.execute_queue_set_reserve, extend, read, auth, queued, if_true, bind_ok, panicerr, bind_fail]
"""),
    "pool::get_reserve": ("Blend.reserve", """open pool
def Blend.base : Std.I128 := 10#i128
""", """∀ [host : SDK] (e : soroban_sdk.env.Env) (asset : soroban_sdk.address.Address)
  (config : storage.PoolConfig) (cfg : storage.ReserveConfig) (data : storage.ReserveData)
  (scalar : Std.I128) (l : soroban_sdk.ledger.Ledger),
  storage.get_pool_config e = ok config →
  storage.get_res_config e asset = ok cfg →
  storage.get_res_data e asset = ok data →
  soroban_sdk.address.Address.Insts.CoreCloneClone.clone asset = ok asset →
  core.num.I128.pow Blend.base cfg.decimals = ok scalar →
  soroban_sdk.env.Env.ledger e = ok l →
  soroban_sdk.ledger.Ledger.timestamp l = ok data.last_time →
  contract.PoolContract.Insts.PoolContractPool.get_reserve e asset =
    ok (pool.reserve.Reserve.mk asset cfg data scalar)""", """by
  intro host e asset config cfg data scalar l pc rc rd clone pow ledger timestamp
  unfold Blend.base at pow
  simp only [contract.PoolContract.Insts.PoolContractPool.get_reserve, pool.reserve.Reserve.load,
    pc, rc, rd, clone, pow, ledger, timestamp, bind_ok, if_true]
"""),
    "pool::del_auction": ("Blend.remove", """open pool
def Blend.delay : Std.U32 := 500#u32
""", """∀ [host : SDK] (e : soroban_sdk.env.Env) (user : soroban_sdk.address.Address)
  (k now expiry : Std.U32) (l : soroban_sdk.ledger.Ledger) (a : auctions.auction.AuctionData),
  storage.extend_instance e = ok () →
  storage.has_auction e k user = ok true →
  storage.get_auction e k user = ok a →
  a.block + Blend.delay = ok expiry →
  soroban_sdk.env.Env.ledger e = ok l →
  soroban_sdk.ledger.Ledger.sequence l = ok now →
  ¬ (expiry > now) →
  contract.PoolContract.Insts.PoolContractPool.del_auction e k user = (do
    storage.del_auction e k user
    events.PoolEvents.delete_auction e k user)""", """by
  intro host e user k now expiry l a extend present data delay ledger seq old
  unfold Blend.delay at delay
  simp only [contract.PoolContract.Insts.PoolContractPool.del_auction, auctions.auction.delete_stale_auction,
    extend, present, data, delay, ledger, seq, old, bind_ok, if_true, if_false]
"""),
    "pool::gulp": ("Blend.gulp", """open pool
def Blend.action : Std.U32 := 4#u32
def Blend.none : Std.U32 := 0#u32
def Blend.expectedGulp [SDK] (e : soroban_sdk.env.Env) (asset : soroban_sdk.address.Address)
    (r : pool.reserve.Reserve) (delta : Std.I128) : Result Std.I128 := (do
    let amount ← if delta ≤ Blend.zero then ok Blend.zero else do
      let credit ← r.data.backstop_credit + delta
      pool.reserve.Reserve.store {r with data := {r.data with backstop_credit := credit}} e
      ok delta
    events.PoolEvents.gulp e asset amount
    ok amount)
""", """∀ [host : SDK] (e : soroban_sdk.env.Env) (asset addr : soroban_sdk.address.Address)
  (p : pool.pool.Pool) (r : pool.reserve.Reserve) (tc : sep_41_token.TokenClient)
  (bal supply sum debts net delta : Std.I128),
  storage.extend_instance e = ok () →
  pool.pool.Pool.load e = ok p →
  Blend.action + Blend.none = ok Blend.action →
  lift (UScalar.cast .U32 Blend.action) = ok Blend.action →
  pool.pool.Pool.require_action_allowed p e Blend.action = ok () →
  pool.reserve.Reserve.load e p.config asset = ok r →
  sep_41_token.TokenClient.new e asset = ok tc →
  soroban_sdk.env.Env.current_contract_address e = ok addr →
  sep_41_token.TokenClient.balance tc addr = ok bal →
  pool.reserve.Reserve.total_supply r e = ok supply →
  supply + r.data.backstop_credit = ok sum →
  pool.reserve.Reserve.total_liabilities r e = ok debts →
  sum - debts = ok net →
  bal - net = ok delta →
  contract.PoolContract.Insts.PoolContractPool.gulp e asset = Blend.expectedGulp e asset r delta""", """by
  intro host e asset addr p r tc bal supply sum debts net delta ext load add cast allowed reserve client self balance totals plus debt sub minus
  unfold Blend.action Blend.none at *
  unfold Blend.expectedGulp Blend.zero
  simp only [contract.PoolContract.Insts.PoolContractPool.gulp, pool.gulp.execute_gulp, ext, load, add,
    cast, allowed, reserve, client, self, balance, totals, plus, debt, sub, minus, bind_ok]
"""),
}


def _prelude(target, modules):
    external, types, funs_external, funs = (modules[f + ".lean"] for f in _FILES)
    nominal = "axiom soroban_sdk.map.Map (K : Type _) (V : Type _) : Type"
    if nominal in external:
        external = external.replace(nominal, "")
        types = types.replace("namespace pool", "namespace pool\ninductive soroban_sdk.map.Map "
                              "(K V : Type) where | token : Nat → soroban_sdk.map.Map K V", 1)
    if target == "pool::gulp":
        # A local variable named pool shadows the namespace of the same name.
        for old, new in (("let pool ← pool.pool.Pool.load e", "let loaded ← pool.pool.Pool.load e"),
                         ("Pool.require_action_allowed pool e i1", "Pool.require_action_allowed loaded e i1"),
                         ("Reserve.load e pool.config asset", "Reserve.load e loaded.config asset")):
            require(funs.count(old) == 1, "changed local binding in gulp")
            funs = funs.replace(old, new)
    return _interface(external, types, funs_external, funs) + _LEAN[target][1]


def _recover(scan, target, endpoint):
    package, name = target.split("::")
    project = scan["packages"][package]
    folder = Path(project["wasm"]["path"]).resolve(strict=True).parent
    ep, = (r for r in project["endpoints"] if r["name"] == name)
    graph = endpoint["closure"]
    require(ep["generated_roots"] == [graph["root"]] and fingerprint(ep["abi"]) == endpoint["abi_sha256"] and
            fingerprint({k: v for k, v in graph.items() if k != "sha256"}) == graph["sha256"],
            "changed helper graph or ABI")
    attempt, = (row for row in project["attempts"] if row["mode"] == "codec" and row.get("endpoint") == name)
    flags = attempt["flags"]["charon"]
    path = Path(flags[flags.index("--dest-file") + 1]).resolve(strict=True)
    pin = attempt["artifacts"]["contract.llbc"]
    require(attempt["status"] == "failed" and path.parent.parent == folder and
            path.name == "contract.llbc" and fingerprint([ep["abi"], endpoint["source"], graph["sha256"], pin])
            == _PINS[target], "unrecognized original Blend extraction")
    workspace = Path(scan["workspace"]).resolve(strict=True)
    for row in (endpoint["source"], *graph["helpers"], *graph["generated"]):
        source = workspace / row["file"]
        require(source.resolve(strict=True) == source and source.is_relative_to(workspace) and
                digest(source) == row["source_sha256"], "changed Blend source or helper")
    boundary = folder.parents[1] / "translation-repair" / package / "boundary"
    report = read(boundary / "report.json")
    original = endpoint["boundary_translation"]
    require(report["translations"][name] == original, "different original boundary report")
    batch = original["batch"]
    original_pins = report["attempts"][batch - 1]["artifacts"]
    root = boundary / f"batch-{batch}"
    require(all(digest(root / rel) == original_pins[rel] for rel in ("contract.llbc", "EndpointScan/Funs.lean")),
            "changed original boundary artifacts")
    modules, pins = unit_recovery.generate(path, pin)
    diverging_calls.recorded(root / "contract.llbc")
    bindings = dict(funs_sha256=original_pins["EndpointScan/Funs.lean"], llbc_sha256=original_pins["contract.llbc"],
                    codec_llbc_sha256=pin, recovered_llbc_sha256=pins["normalized_llbc_sha256"],
                    recovered_funs_sha256=pins["funs_sha256"], normalization_sha256=pins["normalization_sha256"],
                    modules_sha256=pins["modules_sha256"])
    return _prelude(target, modules), bindings


def candidates(scan, target, record, endpoint):
    if target not in _PINS or "boundary_translation" not in endpoint:
        return []
    require(record["entrypoints"] == [target], "different Blend claim endpoint")
    prelude, bindings = _recover(scan, target, endpoint)
    require(_hash(prelude) == _PRELUDES[target], "different generated Blend Lean modules")
    bindings["prelude_sha256"] = _hash(prelude)
    for model in reviewed_claims.models(record, endpoint):
        fields = {k: model[k] for k in ("statement", "assumptions", "scope", "coverage", "bindings")}
        bindings["frozen_model_sha256"] = reviewed_claims.freeze(record, endpoint, **fields)["sha256"]
    name, _, statement, proof = _LEAN[target]
    assumptions = [
        "Aeneas was regenerated from failed Charon extraction by adding an unreachable panic successor "
        "to terminal SDK calls returning Rust Never. Each original call is preserved.",
        "The extraction uses the recorded ethnum compatibility adjustment and opaque SDK conversions.",
        "External types are nominal handles. The proposition quantifies over SDK operations, under "
        "the listed call-result premises. Call equations alone do not prove physical storage or events.",
        "An error result assumes host rollback to preserve the original ledger. Host and Wasm correspondence "
        "remain open.",
    ]
    if target == "pool::gulp":
        assumptions.append("The local pool variable is renamed to avoid shadowing the pool namespace.")
    return [dict(name=name, statement=statement, proof=proof, coverage=_COVERAGE[target], prelude=prelude,
                 scope="conditional", assumptions=assumptions, bindings=bindings)]
