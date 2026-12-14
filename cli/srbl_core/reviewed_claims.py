"""Freeze typed functional projections separately from their Lean proof attempts.

Only trusted local generators supply Lean. A matched AI review pins the source
hypothesis it saw, never the derived proposition or independent business intent.
No proof status is conferred by this module.
"""
from copy import deepcopy
from hashlib import sha256
import re

from . import obligations
from .evidence import fingerprint
from .execution import CheckError, require
from .manifest import string, string_list


def _pin(value):
    return isinstance(value, str) and re.fullmatch("[0-9a-f]{64}", value) is not None


def _bytes(text):
    return sha256(text.encode()).hexdigest()


def _location(site, method):
    pin = site[method]
    require(_pin(pin) and _pin(site["source_sha256"]) and string(site["file"]) and
            type(site["line"]) is int and type(site["end_line"]) is int and
            0 < site["line"] <= site["end_line"], "invalid source citation")
    return dict(file=site["file"], line=site["line"], end_line=site["end_line"],
                source_sha256=site["source_sha256"], method_sha256=pin)


def _identity(endpoint, target):
    package, name = target.split("::")
    source, closure = endpoint["source"], endpoint["closure"]
    root = closure["root"]
    require(package and name and _pin(endpoint["abi_sha256"]) and source["status"] == "resolved" and
            source["evidence"] == "charon" and closure["status"] in ("partial", "complete") and
            root and root["local"] and root["body_available"] and
            root["path"].split("::")[0] == package.replace("-", "_") and
            root["path"].split("::")[-1] == name and source["file"] == root["file"] and
            source["line"] <= root["line"] <= source["end_line"],
            "unresolved implementation or changed dispatcher")
    require(closure["sha256"] == fingerprint({k: v for k, v in closure.items() if k != "sha256"}),
            "changed helper inventory")
    return [_location(source, "method_sha256"), *(_location(h, "sha256") for h in closure["helpers"])]


def _review(record, target, endpoint, locations):
    obligations._check(record)
    require(record["entrypoints"] == [target] and record["source"] == record["intent"] == "inferred"
            and record["locked"] is False and record["status"] == "open" and not record["assumptions"]
            and record["predicate"] is None and record["ai_review"] == dict(status="matched", issues=[]),
            "expected one inferred hypothesis with matched source review")
    claim, review, deps = record["hypothesis"], record["resolution"], record["dependencies"]
    abi = record["abi"][target]
    require(set(record["abi"]) == {target} and abi["name"] == target.split("::")[1] and
            fingerprint(abi) == endpoint["abi_sha256"] and
            deps["source_locations"][target] == endpoint["source"] and
            deps["rust_sources"][target] == locations[0]["source_sha256"] and
            deps["helper_closures"][target] == endpoint["closure"]["sha256"],
            "reviewed ABI, implementation or helper digest changed")
    context = deps["discovery"]
    n = len(context["sources"])
    require(0 < n <= min(len(locations), 13) and context["sources"] == locations[:n] and
            context["closure_sha256"] == endpoint["closure"]["sha256"] and
            context["incomplete"] is (n < len(locations) or endpoint["closure"]["status"] != "complete") and
            review["context_sha256"] == fingerprint(context), "changed source context")
    refs = claim["references"]
    # Discovery may return an empty counter-scenario list. Any observed scenario
    # flags the review, so it can never reach a matched projection.
    require(set(claim) - {"scenarios"} == {"hypothesis", "references"} and
            claim.get("scenarios", []) == [] and record["description"] == claim["hypothesis"] and
            string(claim["hypothesis"]) and len(claim["hypothesis"]) <= 512 and
            claim["hypothesis"].isprintable() and isinstance(refs, list) and 0 in refs and
            all(type(i) is int and 0 <= i < n for i in refs) and len(set(refs)) == len(refs),
            "invalid reviewed hypothesis or references")
    require(review["source"] == "ai" and review["response_sha256"] == review["claim_sha256"] ==
            fingerprint(claim) and review["review_sha256"] == fingerprint(record["ai_review"]),
            "review does not match the hypothesis")
    return dict(origin="reviewed_hypothesis", record_sha256=record["sha256"], hypothesis=claim,
                claim_sha256=review["claim_sha256"], review_sha256=review["review_sha256"],
                context_sha256=review["context_sha256"], incomplete=context["incomplete"],
                citations=[locations[i] for i in refs])


def _freeze(endpoint, target, record, *, statement, assumptions, scope, coverage, bindings):
    require(scope in ("source", "conditional", "model") and
            (scope != "source" or endpoint["translation"] == "translated"),
            "source scope requires a native translation")
    require(string(statement) and string(coverage) and string_list(assumptions) and assumptions and
            isinstance(bindings, dict) and "prelude_sha256" in bindings and
            all(string(k) and _pin(v) for k, v in bindings.items()), "invalid typed projection or bindings")
    locations = _identity(endpoint, target)
    provenance = (_review(record, target, endpoint, locations) if record is not None else
                  dict(origin="source_projection", citations=locations, review_sha256=None, claim_sha256=None))
    result = dict(format="srbl-frozen-functional-claim-v1", target=target, statement=statement,
                  statement_sha256=_bytes(statement), assumptions=assumptions, scope=scope, coverage=coverage,
                  bindings=bindings, source=endpoint["source"], closure_sha256=endpoint["closure"]["sha256"],
                  abi_sha256=endpoint["abi_sha256"], endpoint_sha256=fingerprint(endpoint),
                  intent="inferred", correspondence="open", **provenance)
    return deepcopy(dict(result, sha256=fingerprint(result)))


def freeze(record, endpoint, *, statement, assumptions, scope, coverage, bindings):
    """Bind the exact proposition to its independently reviewed source hypothesis."""
    try:
        target, = record["entrypoints"]
        return _freeze(endpoint, target, record, statement=statement, assumptions=assumptions,
                       scope=scope, coverage=coverage, bindings=bindings)
    except (KeyError, TypeError, IndexError, AttributeError, ValueError) as error:
        raise CheckError("incomplete reviewed projection") from error


def freeze_source(endpoint, target, *, statement, assumptions, scope, coverage, bindings):
    """Bind a locally generated projection without attributing it to a reviewer."""
    try:
        return _freeze(endpoint, target, None, statement=statement, assumptions=assumptions,
                       scope=scope, coverage=coverage, bindings=bindings)
    except (KeyError, TypeError, IndexError, AttributeError, ValueError) as error:
        raise CheckError("incomplete source projection") from error


def _args(frozen):
    require(isinstance(frozen, dict), "expected a frozen functional claim")
    return {k: frozen.get(k) for k in ("statement", "assumptions", "scope", "coverage", "bindings")}


def validate(frozen, record, endpoint):
    require(freeze(record, endpoint, **_args(frozen)) == frozen, "changed reviewed projection")


def validate_source(frozen, endpoint, target):
    require(freeze_source(endpoint, target, **_args(frozen)) == frozen, "changed source projection")


# Closed library of partial specifications. None of the strings supplied by
# a reviewer, the source tree or the ABI is interpolated into Lean code.
_PRELUDE = """namespace SrblProjection
def allowance (now : Nat) (entry : Option (Int × Nat)) : Int :=
  match entry with
  | none => 0
  | some (value, expiry) => if expiry < now then 0 else value

def balance (entries : Nat → Option Int) (address : Nat) : Int × (Nat → Option Int) :=
  ((entries address).getD 0, entries)

def weight (table : Option (Nat → Option (Int × Int))) (key : Nat) : Option Int :=
  (table.bind (fun t => t key)).map Prod.snd

def spot (a b wa wb scale : Nat) : Nat :=
  let ratio := (a * scale / wa) * scale / (b * scale / wb)
  ratio * scale / scale

def swap (outAmount maxIn limit paid price : Int) : Option (Int × Int) :=
  if outAmount > 0 ∧ maxIn > 0 ∧ limit ≥ 0 then
    if paid > 0 ∧ paid ≤ maxIn then
      if price ≤ limit then some (paid, price) else none
    else none
  else none

def insertFresh {α : Type} (old : Option α) (value : α) : Bool × Option α :=
  if old.isSome then (false, old) else (true, some value)

def registerPool (registry : Nat → Bool) (controller id : Nat) : (Nat → Bool) × (Nat × Nat) :=
  ((fun key => if key = id then true else registry key), (controller, id))

def backing (tokens shares blnd usdc pct : Int) : Int × Int × Int × Int × Int :=
  let q := if shares > 0 then pct else 0
  if tokens > 0 then (tokens, shares, blnd, usdc, q) else (0, shares, 0, 0, q)

def readUser {α : Type} (entry : Option (Int × List α)) : Int × List α :=
  entry.getD (0, [])

def withdraw (amount balance : Int) : Bool × Int :=
  if amount < 0 then (false, balance) else (true, balance - amount)

def store {α : Type} (cells : Nat → Option α) (key : Nat) (value : α) : Nat → Option α :=
  fun i => if i = key then some value else cells i

def cancel {α : Type} (auth : Bool) (cells : Nat → Option α) (key : Nat) : Nat → Option α :=
  if auth then fun i => if i = key then none else cells i else cells

def mustRead {α : Type} (cell : Option α) : Except Unit α × Option α :=
  (match cell with | some v => .ok v | none => .error (), cell)

def positions {α : Type} (empty : α) (cell : Option α) : α × Option α :=
  (cell.getD empty, cell)

def emissions {α : Type} (cell : Option α) : Option α × Bool :=
  match cell with | some v => (some v, true) | none => (none, false)

def auctionAllowed (kind : Nat) (uniqueBid uniqueLot : Bool) : Bool :=
  if uniqueBid && uniqueLot then decide (kind ≤ 2) else false

def updateAllowed (positionsCap : Nat) (collateral : Int) : Bool :=
  decide (positionsCap ≥ 2) && decide (collateral ≥ 0)
end SrblProjection
open SrblProjection
"""


def _case(helper, inputs, output, markers, coverage, statement, proof, assumptions=()):
    return (helper, inputs, output, markers, coverage, statement, proof, assumptions)


_ADDRESS_LIST = {"vec": {"element_type": "address"}}
_AMOUNTS = {"vec": {"element_type": "i128"}}
_BYTES32 = {"bytes_n": {"n": 32}}
_I128_PAIR = {"tuple": {"value_types": ["i128", "i128"]}}


def _struct(name):
    return {"udt": {"name": name}}


def _required(helper, inputs, output, field):
    return _case(helper, inputs, output, (field, "stored", "fails" if field == "poolconfig" else "panics"),
                 "A mandatory lookup preserves the cell and returns the stored value or fails on absence.",
                 """∀ (α : Type) (v : α), mustRead (some v) = (.ok v, some v) ∧
                   mustRead (none : Option α) = (.error (), none)""",
                 "by intro α v; exact ⟨rfl, rfl⟩")


def _initialize(helper, inputs, markers):
    return _case(helper, inputs, None, markers,
                 "An occupied slot rejects initialization and preserves its prior value.",
                 "∀ (α : Type) (v old : α), insertFresh (some old) v = (false, some old)",
                 "by intro α v old; rfl")


# Selection markers are only routing hints. Each theorem concerns a bounded
# projection of an independently specified model, never all clauses of a text.
_CASES = {
    "allowance": _case(
        "read_allowance", ["address", "address"], "i128", ("expiration_ledger", "returns 0"),
        "Missing or expired allowance returns zero. Expiry is inclusive.",
        """∀ (now expiry : Nat) (v : Int), allowance now none = 0 ∧
          (expiry < now → allowance now (some (v, expiry)) = 0) ∧
          (now ≤ expiry → allowance now (some (v, expiry)) = v)""",
        """by
  intro now expiry v
  refine ⟨rfl, ?_, ?_⟩
  · intro h; simp [allowance, h]
  · intro h; simp [allowance, Nat.not_lt.mpr h]"""),
    "balance": _case(
        "read_balance", ["address"], "i128", ("stored", "balance", "returns 0"),
        "Balance lookup defaults to zero without changing any stored balances.",
        """∀ (s : Nat → Option Int) (k : Nat), (balance s k).2 = s ∧
          (s k = none → (balance s k).1 = 0) ∧
          (∀ v, s k = some v → (balance s k).1 = v)""",
        """by
  intro s k
  refine ⟨rfl, ?_, ?_⟩
  · intro h; simp [balance, h]
  · intro v h; simp [balance, h]"""),
    "get_normalized_weight": _case(
        "read_record", ["address"], "i128", ("weight", "map", "fails"),
        "Lookup extracts weight and fails if the record map or token is absent.",
        """∀ (t : Nat → Option (Int × Int)) (k : Nat), weight none k = none ∧
          (t k = none → weight (some t) k = none) ∧
          (∀ b w, t k = some (b, w) → weight (some t) k = some w)""",
        """by
  intro t k
  refine ⟨rfl, ?_, ?_⟩
  · intro h; simp [weight, h]
  · intro b w h; simp [weight, h]"""),
    "get_spot_price_sans_fee": _case(
        "calc_spot_price", ["address", "address"], "i128", ("floor", "swap_fee 0"),
        "On successful nonnegative fixed-point division, the zero-fee factor preserves the floored ratio.",
        """∀ (a b wa wb scale : Nat), 0 < scale → 0 < wa → 0 < wb → 0 < b * scale / wb →
          spot a b wa wb scale = (a * scale / wa) * scale / (b * scale / wb)""",
        "by intro a b wa wb scale hs _ _ _; unfold spot; exact Nat.mul_div_cancel _ hs",
        ("Operands are nonnegative and all fixed-point operations succeed without overflow.",)),
    "swap_exact_amount_out": _case(
        "execute_swap_exact_amount_out", ["address", "i128", "address", "i128", "i128", "address"],
        _I128_PAIR, ("amount_in", "max_price", "spot_price_after"),
        "Successful input and price guards enforce the exact-output limits.",
        """∀ (outAmt maxIn limit paid price x y : Int),
          swap outAmt maxIn limit paid price = some (x, y) →
          0 < outAmt ∧ 0 < maxIn ∧ 0 ≤ limit ∧ 0 < x ∧ x ≤ maxIn ∧ y ≤ limit""",
        """by
  intro outAmt maxIn limit paid price x y h
  unfold swap at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩""",
        ("The model takes the calculated token amount and post-swap price as parameters.",)),
    "init": _initialize("execute_init", [_BYTES32], ("wasmhash", "alreadyinitialized")),
    "new_c_pool": _case(
        "execute_new_c_pool", [_BYTES32, "address", _ADDRESS_LIST, _AMOUNTS, _AMOUNTS, "i128"], "address",
        ("iscpool", "controller", "event"),
        "Registration sets membership for the deployed address and records the controller and address.",
        """∀ (s : Nat → Bool) (controller id : Nat),
          (registerPool s controller id).1 id = true ∧
          (registerPool s controller id).2 = (controller, id) ∧
          (∀ k, k ≠ id → (registerPool s controller id).1 k = s k)""",
        """by
  intro s controller id
  refine ⟨by simp [registerPool], rfl, ?_⟩
  intro k h; simp [registerPool, h]""",
        ("Authorization, salt derivation, deployment and initialization have already succeeded.",)),
    "pool_data": _case(
        "load_pool_backstop_data", ["address"], _struct("PoolBackstopData"), ("tokens <= 0", "q4w_pct"),
        "Nonpositive token holdings zero both underlying balances while preserving shares.",
        """∀ (t s b u q : Int), t ≤ 0 →
          backing t s b u q = (0, s, 0, 0, if s > 0 then q else 0)""",
        "by intro t s b u q h; simp [backing, Int.not_lt.mpr h]",
        ("The model takes the previously computed underlying balances and queued percentage as inputs.",)),
    "user_balance": _case(
        "get_user_balance", ["address", "address"], _struct("UserBalance"), ("shares: 0", "q4w: []"),
        "Absent user balance defaults to zero shares and empty queue, present values pass through.",
        """∀ (α : Type) (v : Int × List α), readUser (some v) = v ∧
          readUser (none : Option (Int × List α)) = (0, [])""",
        "by intro α v; exact ⟨rfl, rfl⟩"),
    "withdraw": _case(
        "execute_withdraw", ["address", "address", "i128"], "i128", ("negative", "no balance update"),
        "A negative withdrawal fails before the modeled balance transition.",
        "∀ (amount b : Int), amount < 0 → withdraw amount b = (false, b)",
        "by intro amount b h; simp [withdraw, h]",
        ("Authorization has succeeded. Transfers and event publication are outside the projection.",)),
    "pool_ctor": _case(
        "require_valid_pool_config", ["address", "string", "address", "u32", "u32", "i128", "address", "address"],
        None, ("min_collateral < 0", "invalidpoolconfigargs"),
        "Negative minimum collateral prevents approval of an initial pool configuration.",
        """∀ (cap : Nat) (minCollateral : Int), minCollateral < 0 →
          updateAllowed cap minCollateral = false""",
        "by intro cap minCollateral h; simp [updateAllowed, Int.not_le.mpr h]",
        ("Admin authorization and preceding checks succeeded.",)),
    "__constructor": _case(
        "set_pool_init_meta", [_struct("PoolInitMeta")], None, ("pool_init_meta", "read"),
        "A successful metadata write can be read back at its instance key.",
        """∀ (α : Type) (s : Nat → Option α) (key : Nat) (v : α),
          store s key v key = some v ∧ (∀ k, k ≠ key → store s key v k = s k)""",
        """by
  intro α s key v
  refine ⟨by simp [store], ?_⟩
  intro k h; simp [store, h]"""),
    "cancel_set_reserve": _case(
        "execute_cancel_queued_set_reserve", ["address"], None, ("resinit", "removed", "authorization"),
        "Authorized cancellation clears the requested entry. Denial preserves the queue.",
        """∀ (α : Type) (s : Nat → Option α) (key : Nat),
          cancel true s key key = none ∧ cancel false s key = s ∧
          (∀ k, k ≠ key → cancel true s key k = s k)""",
        """by
  intro α s key
  refine ⟨by simp [cancel], rfl, ?_⟩
  intro k h; simp [cancel, h]""",
        ("A Boolean supplies the admin authorization result. Event publication is outside the model.",)),
    "get_auction": _required("get_auction", ["u32", "address"], _struct("AuctionData"), "auctiondata"),
    "get_config": _required("get_pool_config", [], _struct("PoolConfig"), "poolconfig"),
    "get_positions": _case(
        "get_user_positions", ["address"], _struct("Positions"), ("stored", "env_default"),
        "Reading positions returns the stored value or the supplied default without inserting it.",
        """∀ (α : Type) (empty v : α), positions empty (some v) = (v, some v) ∧
          positions empty none = (empty, none)""",
        "by intro α empty v; exact ⟨rfl, rfl⟩"),
    "get_user_emissions": _case(
        "get_user_emissions", ["address", "u32"], {"option": {"value_type": _struct("UserEmissionData")}},
        ("some", "none", "ttl"),
        "Reading emissions returns the original option and requests TTL extension exactly on a hit.",
        """∀ (α : Type) (entry : Option α), emissions entry = (entry, entry.isSome)""",
        "by intro α entry; cases entry <;> rfl"),
    "new_auction": _case(
        "create_auction", ["u32", "address", _ADDRESS_LIST, _ADDRESS_LIST, "u32"], _struct("AuctionData"),
        ("0, 1, or 2", "duplicate"), "Unsupported types or duplicate bid or lot keys reject the auction.",
        """∀ (kind : Nat) (b l : Bool), (2 < kind ∨ b = false ∨ l = false) →
          auctionAllowed kind b l = false""",
        """by
  intro kind b l h
  cases b <;> cases l <;> simp [auctionAllowed] at * <;> omega""",
        ("Bid and lot uniqueness are inputs to the modeled guard.",)),
    "queue_set_reserve": _initialize("execute_queue_set_reserve", ["address", _struct("ReserveConfig")],
                                     ("already", "queued", "badrequest")),
    "update_pool": _case(
        "require_valid_pool_config", ["u32", "u32", "i128"], None, ("min_collateral < 0", "max_positions < 2"),
        "Negative minimum collateral or a position cap below two prevents approval of an update.",
        """∀ (cap : Nat) (minCollateral : Int), (minCollateral < 0 ∨ cap < 2) →
          updateAllowed cap minCollateral = false""",
        """by
  intro cap minCollateral h
  simp [updateAllowed]
  omega""",
        ("Admin authorization and preceding checks succeeded.",)),
}


# Exact reviewed draft including its citation indices. Changes in wording,
# polarity or scope require a new mapping, even if the same ABI is present.
# pool-factory::__constructor, pool::get_auction, contracts::allowance and
# contracts::balance pin fresh discovery drafts from one provider that passed a
# second, independent source review by the other provider on the same packet.
_REVIEWED = {
    "backstop::pool_data": "cab4a564e315d3f9d58c534f856da48e3fdd67236ab87b405838e002062c6139",
    "backstop::user_balance": "2cb86cb9706a8c35602e88977a9a1a3d0a20855a58cf3791b96c01af74f976f0",
    "backstop::withdraw": "91b362092a18acd3b0bcc5c3048d5f0efb22e0a04245785050a2f76f0025d0ef",
    "pool-factory::__constructor": "3acef8bcd55e10dd543054a3b7076912f4d900c22e4835506dd8d8621ca5cd1f",
    "pool::__constructor": "784e0d41901e35b47c86033f1962685242d258b3c9d8197073c5fc7a9679c119",
    "pool::cancel_set_reserve": "5b36cb47449a3fc83378ee227151866246f16b779f1f06391a9972f48b30f529",
    "pool::get_auction": "5839abf6218519fc4ffdd04e0b3cf6b5374231289f91620d8277233e817e003d",
    "pool::get_config": "dd03ca320b5c500b1d91c51050daf467bc6f54bec40dc8c7987e7a75b284bdf7",
    "pool::get_positions": "ac6777344e64f97fe7f7d503d97fa9b157a6fed5004ceb279bb1038b9a6747cd",
    "pool::get_user_emissions": "d763ffdd24d7fbe4820ffb05a836464b82079bf564a9751808ed57940325405e",
    "pool::new_auction": "31cbebd63b8705517b3a87cf3fbb4decb37192109141ac321f736e70d5ef05b6",
    "pool::queue_set_reserve": "6219a1a0771d0446871d0f5b5e4d94b9329e2318f67ae38784868a860574eb3d",
    "pool::update_pool": "0bab2500c988c9d90cd9af17ea4e161d53b1821f298328788b93331c643f0446",
    "contracts::allowance": "f5175324af1064b54403cff920f3129cb689bf5c816721be73791001273011e6",
    "contracts::balance": "96c3a41f307b942c6f139aafa06406e55f1ff4573e3d1a9beb1c315b5aedff46",
    "contracts::get_normalized_weight": "5f25943cccdfea108959b2f25df43ab523301043aec1493c9349031206ff4f25",
    "contracts::get_spot_price_sans_fee": "b609f9cd0e53c88d1c4ad55d980085eb69ac3e129deb88f6fb7fc25d3809e0f7",
    "contracts::swap_exact_amount_out": "4b1293991db0a1ac75c9d8994a9df38467e7b0130ca57a4e02ff3e334e559883",
    "factory::init": "9449446e955475f8a3bd3f60897ab85471f4a52043f7d48a4fb8567ec6915af9",
    "factory::new_c_pool": "47587ac3ecb3b2819e9e12526659535ac3456612203d9c4bc5748d9d321ecb3a",
}


def models(record, endpoint):
    """Emit only locally mapped, typed projections, always with model scope."""
    if record.get("ai_review") != dict(status="matched", issues=[]) or not record.get("hypothesis"):
        return []
    if len(record.get("entrypoints", [])) != 1:
        return []
    target, = record["entrypoints"]
    if _REVIEWED.get(target) != fingerprint(record["hypothesis"]):
        return []
    key = "pool_ctor" if target == "pool::__constructor" else target.split("::")[1]
    helper, inputs, output, markers, coverage, statement, proof, extra = _CASES[key]
    try:
        provenance = _review(record, target, endpoint, _identity(endpoint, target))
        abi = record["abi"][target]
        require([i["type"] for i in abi["inputs"]] == inputs and
                abi["outputs"] == ([] if output is None else [output]), "incompatible projection ABI")
        require(all(m in record["description"].casefold() for m in markers),
                "reviewed wording does not support this projection")
        cited = [endpoint["closure"]["helpers"][i-1]["path"].split("::")[-1]
                 for i in record["hypothesis"]["references"] if i > 0]
        require(helper in cited, "missing citation for the projected helper")
    except (ValueError, KeyError, TypeError, IndexError, AttributeError) as error:
        raise CheckError("incomplete projection inputs") from error
    assumptions = [
        "Only the stated model projection is checked. Rust, SDK and host correspondence remain open.",
        "Values represent decoded inputs and storage at the selected keys. TTL, metering and unrelated "
        "effects are omitted except where explicitly modeled.",
        *extra,
    ]
    if provenance["incomplete"]:
        assumptions.append("Discovery had only a partial view of the local dependencies.")
    return [dict(name="SrblProjection.check_" + key, prelude=_PRELUDE, proof=proof, statement=statement,
                 scope="model", assumptions=assumptions, coverage=coverage,
                 bindings=dict(prelude_sha256=_bytes(_PRELUDE)))]
