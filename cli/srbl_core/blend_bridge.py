"""Checked conditional refinements of reviewed Blend projections.

Use the actual Aeneas endpoint definitions. A helper postcondition is an
explicit premise, never source credit for that helper or for this endpoint.
"""
from pathlib import Path
import re
from textwrap import indent

from . import blend_codec, blend_proofs, reviewed_claims
from . import diverging_calls
from .execution import digest, require
from .pipeline import read
from .translation_review import _declarations


_BOUNDARY = {
    "backstop::withdraw": "1739a1b55586ece6b499b6940af4d3edca22a56c4c5a4e0badb4d5cc77aed0e1",
    "pool::new_auction": "44840f8887df2ef128e59463673f062cda622a663eab39389491a731a8db33be",
    "pool::update_pool": "6fd72112f836a5749ad4087d6a35124aeb04d6bf34597e0c796e9c28688a3786",
}


def _prepare(scan, target, endpoint):
    package, name = target.split("::")
    project = scan["packages"][package]
    folder = Path(project["wasm"]["path"]).resolve().parent
    boundary = folder.parents[1] / "translation-repair" / package / "boundary"
    report = read(boundary / "report.json")
    source = endpoint["boundary_translation"]
    require(source["status"] == "conditional" and report["translations"][name] == source,
            "changed conditional translation")
    matches = []
    for attempt in report["attempts"]:
        if attempt["status"] != "generated":
            continue
        path = Path(attempt["lean"]).resolve(strict=True)
        require(path.parent.parent.parent == boundary and path.name == "Funs.lean", "unbound extracted method")
        span = source["span"]
        key = (source["file"], *(span[pos][k] for pos in ("beg", "end") for k in ("line", "col")))
        if _declarations(path).get(key) == [(source["root"], source["declaration_sha256"])]:
            matches.append((path, attempt["artifacts"]))
    require(len(matches) == 1, "expected one checked declaration")
    (artifact, pins), = matches
    modules = []
    for file in blend_proofs._FILES:
        text = (artifact.parent / (file + ".lean")).read_bytes().decode()
        require(blend_proofs._hash(text) == pins["EndpointScan/" + file + ".lean"], "changed generated module")
        modules.append(text)
    bindings = dict(zip(blend_proofs._HASHES, map(blend_proofs._hash, modules)))
    require(blend_proofs._pin(endpoint, bindings) == _BOUNDARY[target], "different Blend boundary")
    llbc = artifact.parent.parent / "contract.llbc"
    require(digest(llbc) == pins["contract.llbc"], "changed conditional Charon input")
    bindings.update(llbc_sha256=pins["contract.llbc"], declaration_sha256=source["declaration_sha256"])
    diverging_calls.bind(bindings, llbc)
    workspace = Path(scan["workspace"]).resolve()
    for location in [endpoint["source"], *endpoint["closure"]["helpers"]]:
        file = workspace / location["file"]
        require(file.resolve(strict=True) == file and file.is_relative_to(workspace) and
                digest(file) == location["source_sha256"], "changed Rust method or helper")
    # The boundary extraction groups unrelated contracts. Elaborate the exact
    # audited root and all typed external interfaces, omitting sibling methods.
    namespace, relative = source["root"].split(".", 1)
    require(namespace == package, "unexpected contract namespace")
    text = modules[-1]
    pos = text.index("def " + relative + "\n")
    definition = text[pos:text.index("\n\n", pos)]
    require(blend_proofs._hash(definition) == source["declaration_sha256"], "changed boundary body")
    modules[-1] = f"noncomputable section\nnamespace {namespace}\n{definition}\nend {namespace}\n"
    return dict(prelude=blend_codec.interface(*modules), bindings=bindings, assumptions=diverging_calls.evidence(llbc).get("assumptions", []) + [
        "The generated wrapper uses the extraction-only ethnum compatibility adjustment. "
        "Local helpers and SDK operations are abstract. Earlier operations succeed as specified.",
        "The opaque helper must implement the stated rejection condition. Its implementation and "
        "the guard inputs remain to be verified. No concrete effects, rollback or host correspondence follow."])


_HEADER = "∀ [host : SDK] (e : soroban_sdk.env.Env)"
_ADDR = "soroban_sdk.address.Address"
_POOL = "contract.PoolContract.Insts.PoolContractPool."
_ADMIN = ["storage.extend_instance e = ok ()", "storage.get_admin e = ok admin",
          "soroban_sdk.address.Address.require_auth admin = ok ()"]


def _reject(method, variables, args, premises, helper, guard, condition, model_step, coverage):
    statement = (_HEADER + " " + variables + ",\n" + " →\n".join(
        [*premises, f"({guard} → {helper} = fail panic)", condition,
         f"{method} e {args} = fail panic"]))
    hyp = [f"h{i}" for i in range(len(premises))]
    names = " ".join(re.findall(r"\(([\w ]+) :", variables))
    proof = (f"  intro host e {names} {' '.join(hyp)} helper guard\n"
             f"  have rejected := helper ({model_step})\n"
             f"  simp only [{method}, {', '.join(hyp)}, rejected, bind_ok, bind_fail]")
    return statement, proof, coverage


def _withdraw():
    return _reject(
        "contract.BackstopContract.Insts.BackstopContractBackstop.withdraw",
        f"(user pool : {_ADDR}) (amount : Std.I128) (balance : Int)", "user pool amount",
        ["storage.extend_instance e = ok ()", "soroban_sdk.address.Address.require_auth user = ok ()"],
        "backstop.withdrawal.execute_withdraw e user pool amount",
        "SrblProjection.withdraw amount.val balance = (false, balance)", "amount.val < 0",
        "model amount.val balance guard",
        "A negative amount propagates the withdrawal helper's modeled rejection through the authorized wrapper.")


def _auction():
    return _reject(
        _POOL + "new_auction",
        f"(kind : Std.U32) (user : {_ADDR}) (bid lot : soroban_sdk.vec.Vec {_ADDR}) "
        "(pct : Std.U32) (bidUnique lotUnique : Bool)", "kind user bid lot pct",
        ["storage.extend_instance e = ok ()"], "auctions.auction.create_auction e kind user bid lot pct",
        "auctionAllowed kind.val bidUnique lotUnique = false",
        "(2 < kind.val ∨ bidUnique = false ∨ lotUnique = false)",
        "model kind.val bidUnique lotUnique guard",
        "Unsupported types or nonunique bid or lot keys propagate the auction helper's modeled rejection.")


def _update():
    return _reject(
        _POOL + "update_pool", f"(admin : {_ADDR}) (rate cap : Std.U32) (minimum : Std.I128)",
        "rate cap minimum", _ADMIN, "pool.config.execute_update_pool e rate cap minimum",
        "updateAllowed cap.val minimum.val = false", "(minimum.val < 0 ∨ cap.val < 2)",
        "model cap.val minimum.val guard",
        "A negative minimum or a position cap below two propagates the configuration helper's modeled rejection.")


def _get_auction():
    get = f"""soroban_sdk.storage.Temporary.get {blend_proofs._DEBUG}
      {blend_proofs._into("PoolDataKey")}
      auctions.auction.AuctionData.Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever
      temp (storage.PoolDataKey.Auction {{ user := user, auct_type := kind }})"""
    method = _POOL + "get_auction"
    statement = _HEADER + f""" (kind : Std.U32) (user : {_ADDR})
      (s : soroban_sdk.storage.Storage) (temp : soroban_sdk.storage.Temporary)
      (cell : Option auctions.auction.AuctionData) (codec : SrblCodec.Codec auctions.auction.AuctionData W),
      soroban_sdk.address.Address.Insts.CoreCloneClone.clone user = ok user →
      soroban_sdk.env.Env.storage e = ok s →
      soroban_sdk.storage.Storage.temporary s = ok temp →
      {get} = ok ((cell.map codec.encode).bind codec.decode) →
      (∀ value : auctions.auction.AuctionData, {blend_proofs._UNWRAP} (some value) = ok value) →
      {blend_proofs._UNWRAP} (none : Option auctions.auction.AuctionData) = fail panic →
      {method} e kind user = Result.ofOption (mustRead cell).1.toOption panic ∧
        (mustRead cell).2 = cell"""
    statement = "∀ (W : Type), " + statement
    proof = f"""  intro W host e kind user s temp cell codec clone read tempRead slot unwrap absent
  rw [codec.read_after_write] at slot
  simp only [{method}, storage.get_auction, clone, read, tempRead, slot, bind_ok]
  cases cell with
  | none => exact ⟨absent, rfl⟩
  | some value =>
    rw [(model _ value).1]
    exact ⟨unwrap value, rfl⟩"""
    return statement, proof, ("The extracted auction lookup decodes the temporary entry at the auction key. "
                              "Presence yields that auction and absence propagates an unwrap failure.")


def _factory():
    into = blend_proofs._into
    method = "pool_factory.PoolFactoryContract.__constructor"
    setter = f"soroban_sdk.storage.Instance.set {into('Symbol')} {into('PoolInitMeta')} inst symbol value"
    statement = "∀ (W : Type), " + _HEADER + f""" (value : storage.PoolInitMeta)
      (s : soroban_sdk.storage.Storage) (inst : soroban_sdk.storage.Instance)
      (symbol : soroban_sdk.symbol.Symbol) (codec : SrblCodec.Codec storage.PoolInitMeta W)
      (cells : Nat → Option W) (key : soroban_sdk.symbol.Symbol → Nat),
      soroban_sdk.env.Env.storage e = ok s →
      soroban_sdk.storage.Storage.instance s = ok inst →
      soroban_sdk.symbol.Symbol.new e Blend.poolMeta = ok symbol →
      {method} e value = {setter} ∧
      ({setter} = ok () →
        ((store cells (key symbol) (codec.encode value)) (key symbol)).bind codec.decode = some value ∧
        (∀ k, k ≠ key symbol → store cells (key symbol) (codec.encode value) k = cells k))"""
    proof = f"""  intro W host e value s inst symbol codec cells key read instanceRead make
  unfold Blend.poolMeta at make
  refine ⟨?_, ?_⟩
  · simp only [{method}, storage.set_pool_init_meta, read, instanceRead, make, bind_ok]
  · intro _
    have written := model W cells (key symbol) (codec.encode value)
    exact ⟨by rw [written.1]; exact codec.roundtrip value, written.2⟩"""
    return statement, proof, ("The generated constructor calls the instance setter with the exact metadata and "
                              "PoolMeta symbol. In the modeled store a successful write reads back the metadata "
                              "and preserves other cells.")


def _pool_data():
    method = "contract.BackstopContract.Insts.BackstopContractBackstop.pool_data"
    fixed = "I128.Insts.Soroban_fixed_point_mathFixed_pointFixedPoint"
    statement = _HEADER + f""" (addr bs bl us : {_ADDR}) (bal : backstop.pool.PoolBalance)
    (client : dependencies.comet.Client)
    (total b u bp up q price : Std.I128),
    storage.get_pool_balance e addr = ok bal →
    (bal.shares > Blend.zero →
      {fixed}.fixed_div_ceil bal.q4w bal.shares constants.SCALAR_7 = ok (some q)) →
    (∀ n : Std.I128, {blend_proofs._UNWRAP} (some n) = ok n) →
    storage.get_backstop_token e = ok bs →
    storage.get_blnd_token e = ok bl →
    storage.get_usdc_token e = ok us →
    dependencies.comet.Client.new e bs = ok client →
    dependencies.comet.Client.get_total_supply {{client with _phantom := ()}} = ok total →
    dependencies.comet.Client.get_balance {{client with _phantom := ()}} bl = ok b →
    dependencies.comet.Client.get_balance {{client with _phantom := ()}} us = ok u →
    {fixed}.fixed_div_floor b total constants.SCALAR_7 = ok (some bp) →
    {fixed}.fixed_div_floor u total constants.SCALAR_7 = ok (some up) →
    up * Blend.five = ok price →
    bal.tokens.val ≤ 0 →
    ∃ r : backstop.pool.PoolBackstopData, {method} e addr = ok r ∧
      backing bal.tokens.val bal.shares.val bp.val up.val q.val =
        (r.tokens.val, r.shares.val, r.blnd.val, r.usdc.val, r.q4w_pct.val) ∧ r.token_spot_price = price"""
    proof = f"""  intro host e addr bs bl us bal client total b u bp up q price
  intro read queued unwrap hbs hbl hus create supply getB getU floorB floorU spot noTokens
  have hn : ¬ bal.tokens > Blend.zero := Int.not_lt.mpr noTokens
  have expected := model bal.tokens.val bal.shares.val bp.val up.val q.val noTokens
  unfold Blend.five at spot
  unfold Blend.zero at hn queued
  by_cases positive : bal.shares > 0#i128
  · have yes : bal.shares.val > 0 := positive
    rw [if_pos yes] at expected
    refine ⟨{{ tokens := Blend.zero, shares := bal.shares, q4w_pct := q,
               blnd := Blend.zero, usdc := Blend.zero, token_spot_price := price }}, ?_, expected, rfl⟩
    simp only [{method}, backstop.pool.load_pool_backstop_data, read, bind_ok, if_pos positive,
      queued positive, unwrap, hbs, hbl, hus, create, supply, getB, getU, floorB, floorU, spot, if_neg hn]
    rfl
  · have no : ¬ bal.shares.val > 0 := positive
    rw [if_neg no] at expected
    refine ⟨{{ tokens := Blend.zero, shares := bal.shares, q4w_pct := Blend.zero,
               blnd := Blend.zero, usdc := Blend.zero, token_spot_price := price }}, ?_, expected, rfl⟩
    simp only [{method}, backstop.pool.load_pool_backstop_data, read, bind_ok, if_neg positive,
      unwrap, hbs, hbl, hus, create, supply, getB, getU, floorB, floorU, spot, if_neg hn]
    rfl"""
    return statement, proof, ("With successful ledger, peer and fixed-point operations, nonpositive holdings "
                              "yield the reviewed zero-balance projection and preserve the computed price.")


_CASES = {"backstop::pool_data": _pool_data, "pool::get_auction": _get_auction, "pool-factory::__constructor": _factory,
          "backstop::withdraw": _withdraw, "pool::new_auction": _auction,
          "pool::update_pool": _update}


def _compose(target, record, endpoint, model, base):
    frozen = reviewed_claims.freeze(record, endpoint, **{k: model[k] for k in
                                    ("statement", "assumptions", "scope", "coverage", "bindings")})
    statement, proof, coverage = _CASES[target]()
    prelude = base["prelude"] + "\n" + model["prelude"] + "\n"
    if target == "pool-factory::__constructor":
        prelude += 'def Blend.poolMeta : Str := toStr "PoolMeta"\n'
    if target == "backstop::pool_data":
        prelude += 'def Blend.five : Std.I128 := 5#i128\n'
    proof = "by\n  have model : (" + model["statement"] + ") :=\n" + indent(model["proof"], "    ") + "\n" + proof
    bindings = dict(base["bindings"], prelude_sha256=blend_proofs._hash(prelude),
                    frozen_model_sha256=frozen["sha256"])
    assumptions = list(base["assumptions"])
    if target == "pool-factory::__constructor":
        assumptions.append("The instance setter is interpreted as the model's single-key update. The result "
                           "equation pins its arguments. The abstract SDK does not expose a post-state.")
    if target == "pool::get_auction":
        assumptions.append("The temporary getter returns the decoded cell. The unwrap operation returns its "
                           "payload or fails with panic for a missing auction. The model cell is read-only.")
    if target == "backstop::pool_data":
        assumptions.append("The storage helpers, peer lookups, fixed-point computations and checked price "
                           "multiplication produce the intermediate values specified in the proposition.")
    return dict(prelude=prelude, statement=statement, proof=proof, coverage=coverage, scope="conditional",
                bindings=bindings, assumptions=assumptions,
                name="BlendBridge.check_" + target.split("::")[1])


def candidates(scan, target, record, endpoint):
    if target not in _CASES:
        return []
    require(record.get("entrypoints") == [target], "different Blend model target")
    models = reviewed_claims.models(record, endpoint)
    if not models:
        return []
    base = (_prepare(scan, target, endpoint) if target in _BOUNDARY else
            blend_codec.prepare(scan, target, endpoint))
    return [_compose(target, record, endpoint, models[0], base)]
