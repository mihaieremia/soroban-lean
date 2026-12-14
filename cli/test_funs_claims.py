import tempfile
import unittest
from pathlib import Path

from srbl_core import funs_claims
from srbl_core.funs_claims import FunsIndex, ResolutionError, build_outcome_claim, funs_names, path_guard_to_lean, term_to_lean
from srbl_core.map_drafts import _check

RS_LENDING_POOL = Path("/home/truststaking/GitHub/rs-lending-xlm/verification/aeneas/lean/PoolAeneas")
LIBRARY = Path(__file__).resolve().parent.parent / "aeneas-bridge"
DRAFT_BRIDGE_OLEAN = LIBRARY / ".lake/build/lib/lean/SorobanLeanAeneas/DraftBridge.olean"

SAMPLE_TYPES = """namespace market
/-- [market::Market]
    Visibility: public -/
@[rust_type "market::Market"]
structure Market where
  cash : Std.I128
  supplied : Std.I128

/-- [market::DataKey]
    Visibility: public -/
@[discriminant isize, rust_type "market::DataKey"]
inductive DataKey where
| Market : Int → DataKey
deriving DecidableEq

end market
"""

SAMPLE_FUNS = """namespace market

/-- [market::{market::Pool}::withdraw]:
    Source: 'src/lib.rs', lines 31:4-38:5
    Visibility: public -/
def Pool.withdraw
  (asset : Int) (amount : Std.I128) :
  Result Unit
  := do
  let o ← get Market (DataKey.Market asset)
  let m ← core.option.Option.unwrap o
  let fee ← amount / 100#i128
  let o1 ← lift (I128.checked_sub amount fee)
  let net ← core.option.Option.unwrap o1
  let o2 ← lift (I128.checked_sub m.cash net)
  let i ← core.option.Option.unwrap o2
  set (DataKey.Market asset) { m with cash := i }

/-- [market::{market::Pool}::withdraw_opt]:
    Source: 'src/lib.rs', lines 40:4-50:5
    Visibility: public -/
def Pool.withdraw_opt
  (asset : Int) (amount : Std.I128) (is_liq : Bool) (fee : Std.I128) :
  Result Unit
  := do
  let o ← get Market (DataKey.Market asset)
  let m ← core.option.Option.unwrap o
  if is_liq
  then
    let o1 ← lift (I128.checked_sub amount fee)
    let net ← core.option.Option.unwrap o1
    let o2 ← lift (I128.checked_sub m.cash net)
    let i ← core.option.Option.unwrap o2
    set (DataKey.Market asset) { m with cash := i }
  else
    let o2 ← lift (I128.checked_sub m.cash amount)
    let i ← core.option.Option.unwrap o2
    set (DataKey.Market asset) { m with cash := i }

end market
"""


class FunsClaimsTest(unittest.TestCase):
    def test_funs_index_parses_docstrings_params_and_types(self):
        idx = FunsIndex(SAMPLE_FUNS, SAMPLE_TYPES)
        self.assertEqual(idx.resolve_fn("market::{market::Pool}::withdraw"), "market.Pool.withdraw")
        self.assertEqual(idx.resolve_type("market::Market"), "market.Market")
        self.assertEqual(idx.resolve_ctor("market::DataKey", "Market"), "market.DataKey.Market")
        decl = idx.decls["market.Pool.withdraw"]
        self.assertEqual(decl.params, [("asset", "Int"), ("amount", "Std.I128")])
        self.assertEqual(decl.return_ty, "Result Unit")

    def test_funs_names_helper(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "Funs.lean"
            p.write_text(SAMPLE_FUNS)
            names = funs_names(p)
            self.assertEqual(names["market::{market::Pool}::withdraw"], "market.Pool.withdraw")
            self.assertEqual(names["market::{market::Pool}::withdraw_opt"], "market.Pool.withdraw_opt")

    def test_term_and_path_guard_translation(self):
        idx = FunsIndex(SAMPLE_FUNS, SAMPLE_TYPES)
        term = {
            "kind": "Op",
            "op": "eq",
            "args": [
                {"kind": "Arg", "name": "is_liq", "path": []},
                {"kind": "Const", "ty": "Bool", "value": True},
            ],
        }
        self.assertEqual(term_to_lean(term, idx), "(is_liq = true)")
        self.assertEqual(path_guard_to_lean({"term": term, "holds": False}, idx), "¬ ((is_liq = true))")
        key_term = {
            "kind": "Ctor",
            "adt": "market::DataKey",
            "variant": "Market",
            "fields": [{"kind": "Arg", "name": "asset", "path": []}],
        }
        self.assertEqual(term_to_lean(key_term, idx), "(market.DataKey.Market asset)")

    def test_unresolved_fn_fails_closed(self):
        idx = FunsIndex(SAMPLE_FUNS, SAMPLE_TYPES)
        with self.assertRaises(ResolutionError):
            idx.resolve_fn("market::nonexistent")

    @unittest.skipUnless(RS_LENDING_POOL.is_dir(), "rs-lending-xlm PoolAeneas not present")
    def test_rs_lending_pool_aeneas_resolution(self):
        idx = FunsIndex.from_dir(RS_LENDING_POOL)
        for llbc_path, expected in [
            ("pool_aeneas::ops::synced_market", "pool_aeneas.ops.synced_market"),
            ("pool_aeneas::ops::supply::apply", "pool_aeneas.ops.supply.apply"),
            ("pool_aeneas::ops::borrow::accounting", "pool_aeneas.ops.borrow.accounting"),
            ("pool_aeneas::ops::repay::accounting", "pool_aeneas.ops.repay.accounting"),
            ("pool_aeneas::ops::withdraw::accounting", "pool_aeneas.ops.withdraw.accounting"),
            ("pool_aeneas::ops::withdraw::withhold_liquidation_fee", "pool_aeneas.ops.withdraw.withhold_liquidation_fee"),
            ("pool_aeneas::ops::withdraw::gate_and_debit", "pool_aeneas.ops.withdraw.gate_and_debit"),
        ]:
            self.assertEqual(idx.resolve_fn(llbc_path), expected)
        self.assertEqual(
            idx.decls["pool_aeneas.ops.withdraw.accounting"].params,
            [("env", "pool_soroban_sdk_aeneas_shim.Env"), ("is_liquidation", "Bool"), ("entry", "types.pool.PoolWithdrawEntry")],
        )
        closure = idx.call_closure("pool_aeneas.ops.supply.apply")
        self.assertIn("pool_aeneas.market_cache.Cache.load", closure)
        self.assertIn("pool_aeneas.market_cache.Cache.commit", closure)
        self.assertEqual(closure[-1], "pool_aeneas.ops.supply.apply")

    @unittest.skipUnless(DRAFT_BRIDGE_OLEAN.is_file(), "DraftBridge.olean not built")
    def test_lean_checked_branch_frame_and_rfl_tieback(self):
        header = """import SorobanLean.ProofAudit
import SorobanLeanAeneas.DraftBridge

open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.unusedSimpArgs false

namespace TestClaims

structure Market where
  cash : Std.I128
  supplied : Std.I128

inductive DataKey where
| Market : Int → DataKey
deriving DecidableEq

opaque orig_get (T : Type) (k : DataKey) : Result (Option T)
opaque orig_set (k : DataKey) (v : Market) : Result Unit

def withdraw_opt (asset : Int) (amount : Std.I128) (is_liq : Bool) (fee : Std.I128) : Result Unit := do
  let o ← orig_get Market (DataKey.Market asset)
  let m ← core.option.Option.unwrap o
  if is_liq
  then
    let o1 ← lift (I128.checked_sub amount fee)
    let net ← core.option.Option.unwrap o1
    let o2 ← lift (I128.checked_sub m.cash net)
    let i ← core.option.Option.unwrap o2
    orig_set (DataKey.Market asset) { m with cash := i }
  else
    let o2 ← lift (I128.checked_sub m.cash amount)
    let i ← core.option.Option.unwrap o2
    orig_set (DataKey.Market asset) { m with cash := i }

def C.withdraw_opt
    (read : Unit → DataKey → Result (Option Market))
    (write : Unit → DataKey → Market → Result Unit)
    (asset : Int) (amount : Std.I128) (is_liq : Bool) (fee : Std.I128) : Result Unit := do
  let o ← read () (DataKey.Market asset)
  let m ← core.option.Option.unwrap o
  if is_liq
  then
    let o1 ← lift (I128.checked_sub amount fee)
    let net ← core.option.Option.unwrap o1
    let o2 ← lift (I128.checked_sub m.cash net)
    let i ← core.option.Option.unwrap o2
    write () (DataKey.Market asset) { m with cash := i }
  else
    let o2 ← lift (I128.checked_sub m.cash amount)
    let i ← core.option.Option.unwrap o2
    write () (DataKey.Market asset) { m with cash := i }

"""
        tie_stmt = "∀ (asset : Int) (amount : Std.I128) (is_liq : Bool) (fee : Std.I128) (r : Unit), C.withdraw_opt (fun p k => orig_get Market k) (fun p k v => orig_set k v) asset amount is_liq fee = ok r → withdraw_opt asset amount is_liq fee = ok r"
        liq_stmt = (
            "∀ asset amount is_liq fee read write st r, "
            "(is_liq = true) → "
            "(∀ p k, read p k = ok (some st)) → "
            "C.withdraw_opt read write asset amount is_liq fee = ok r → "
            "C.withdraw_opt read (SorobanLeanAeneas.DraftBridge.guard (fun v : Market => v.cash.val = st.cash.val - (amount.val - fee.val)) write) asset amount is_liq fee = ok r"
        )
        frame_stmt = (
            "∀ asset amount is_liq fee read write r, "
            "C.withdraw_opt read write asset amount is_liq fee = ok r → "
            "C.withdraw_opt read (SorobanLeanAeneas.DraftBridge.key_guard (fun k : DataKey => k = DataKey.Market asset) write) asset amount is_liq fee = ok r"
        )
        sig = (
            header
            + f"def tie_back : Prop :=\n  {tie_stmt}\n\n"
            + f"def liq_claim : Prop :=\n  {liq_stmt}\n\n"
            + f"def frame_claim : Prop :=\n  {frame_stmt}\n\nend TestClaims\n"
        )
        body = (
            header
            + f"theorem tie_back : {tie_stmt} := by\n  intro asset amount is_liq fee r h; exact h\n\n"
            + f"theorem liq_claim : {liq_stmt} := by\n  intro asset amount is_liq fee read write st r hliq hread h\n  simp only [C.withdraw_opt, hread, Aeneas.Std.bind_assoc_eq] at h ⊢\n  draft_bridge\n\n"
            + f"theorem frame_claim : {frame_stmt} := by\n  intro asset amount is_liq fee read write r h\n  simp only [C.withdraw_opt, Aeneas.Std.bind_assoc_eq] at h ⊢\n  cases is_liq <;> draft_bridge\n\nend TestClaims\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            from srbl_core.lean import signature_hashes, statement_hashes, theorem_commands
            from srbl_core.execution import run
            d = Path(tmp)
            sig_p = d / "Signatures.lean"
            sig_p.write_text(sig)
            names = ["TestClaims.tie_back", "TestClaims.liq_claim", "TestClaims.frame_claim"]
            expected = signature_hashes(sig_p, names, LIBRARY, d)
            proof_p = d / "Proof.lean"
            proof_p.write_text(body + "\n" + theorem_commands(names, True) + "\n#assert_module_standard_axioms\n")
            run(["lake", "env", "lean", "--root", d, proof_p], LIBRARY, d / "Proof.log", timeout=120)
            self.assertEqual(statement_hashes(d / "Proof.log", names), expected)

    def test_verify_claims_batch(self):
        bridge = LIBRARY / "aeneas-bridge"
        if not (bridge / ".lake/build/lib/lean/SorobanLeanAeneas/ResultLemmas.olean").is_file():
            self.skipTest("aeneas-bridge not built")
        from srbl_core import funs_claims
        claims = {
            "c1": ("∀ (a b r : Std.I128), (a + b) = ok r → r.val = a.val + b.val",
                   "  intro a b r h; exact SorobanLeanAeneas.ResultLemmas.i128_add_eq_ok h"),
            "c2": ("∀ (a b r : Std.I128), (a - b) = ok r → r.val = a.val - b.val",
                   "  intro a b r h; exact SorobanLeanAeneas.ResultLemmas.i128_sub_eq_ok h"),
        }
        res = funs_claims.verify_claims_batch(claims, bridge)
        self.assertTrue(res["c1"][0])
        self.assertTrue(res["c2"][0])

    @unittest.skipUnless(DRAFT_BRIDGE_OLEAN.is_file(), "DraftBridge.olean not built")
    def test_srbl_bridge_outcome_claims_reproduction(self):
        """Reproduce rs-lending SrblBridge.lean outcome claims (supply/borrow/repay/withdraw) via per-helper specs + bind_eq_ok + omega."""
        funs_text = """namespace pool_aeneas

structure Cache where
  cash : Std.I128

structure Snapshot where
  cash : Std.I128

structure SupplyOutcome where
  snapshot : Snapshot

structure BorrowOutcome where
  snapshot : Snapshot

structure RepayOutcome where
  snapshot : Snapshot
  overpayment : Std.I128

structure WithdrawOutcome where
  snapshot : Snapshot
  actual_amount : Std.I128

/-- [pool_aeneas::cache::credit_cash]:
    Visibility: public -/
def cache.credit_cash (c : Cache) (amount : Std.I128) : Result Cache := do
  let o ← lift (I128.checked_add c.cash amount)
  let i ← core.option.Option.unwrap o
  ok { cash := i }

/-- [pool_aeneas::cache::debit_cash]:
    Visibility: public -/
def cache.debit_cash (c : Cache) (amount : Std.I128) : Result Cache := do
  let o ← lift (I128.checked_sub c.cash amount)
  let i ← core.option.Option.unwrap o
  ok { cash := i }

/-- [pool_aeneas::ops::supply::apply]:
    Visibility: public -/
def ops.supply.apply (c : Cache) (amount : Std.I128) : Result SupplyOutcome := do
  let c1 ← cache.credit_cash c amount
  ok { snapshot := { cash := c1.cash } }

/-- [pool_aeneas::ops::borrow::accounting]:
    Visibility: public -/
def ops.borrow.accounting (c : Cache) (amount : Std.I128) : Result BorrowOutcome := do
  let c1 ← cache.debit_cash c amount
  ok { snapshot := { cash := c1.cash } }

/-- [pool_aeneas::ops::repay::accounting]:
    Visibility: public -/
def ops.repay.accounting (c : Cache) (amount : Std.I128) (overpayment : Std.I128) : Result RepayOutcome := do
  let c1 ← cache.credit_cash c amount
  let c2 ← cache.debit_cash c1 overpayment
  ok { snapshot := { cash := c2.cash }, overpayment := overpayment }

/-- [pool_aeneas::ops::withdraw::withhold_liquidation_fee]:
    Visibility: public -/
def ops.withdraw.withhold_liquidation_fee
  (gross : Std.I128) (is_liq : Bool) (fee : Std.I128) :
  Result Std.I128
  := do
  if is_liq
  then
    if fee = 0#i128
    then ok gross
    else
      let o ← lift (I128.checked_sub gross fee)
      core.option.Option.unwrap o
  else ok gross

/-- [pool_aeneas::ops::withdraw::gate_and_debit]:
    Visibility: public -/
def ops.withdraw.gate_and_debit
  (c : Cache) (net : Std.I128) :
  Result Cache
  := do
  let o ← lift (I128.checked_sub c.cash net)
  let i ← core.option.Option.unwrap o
  ok { cash := i }

/-- [pool_aeneas::ops::withdraw::accounting]:
    Visibility: public -/
def ops.withdraw.accounting
  (c : Cache) (gross : Std.I128) (is_liq : Bool) (fee : Std.I128) :
  Result WithdrawOutcome
  := do
  let net ← ops.withdraw.withhold_liquidation_fee gross is_liq fee
  let c1 ← ops.withdraw.gate_and_debit c net
  ok { snapshot := { cash := c1.cash }, actual_amount := gross }

end pool_aeneas
"""
        idx = FunsIndex(funs_text)
        supply_root = idx.resolve_fn("pool_aeneas::ops::supply::apply")
        borrow_root = idx.resolve_fn("pool_aeneas::ops::borrow::accounting")
        repay_root = idx.resolve_fn("pool_aeneas::ops::repay::accounting")
        withdraw_root = idx.resolve_fn("pool_aeneas::ops::withdraw::accounting")

        supply_stmt, supply_proof = build_outcome_claim(
            "supply_cash", supply_root, idx,
            pre_expr="c.cash.val", post_expr="r.snapshot.cash.val", rhs_expr="c.cash.val + amount.val",
            helper_specs=[
                f"  unfold _root_.{supply_root} at h",
                "  obtain ⟨c1, hc1, h1⟩ := SorobanLeanAeneas.ResultLemmas.bind_eq_ok h",
                "  have hcc := credit_cash_spec c amount c1 hc1",
            ],
            extra_tactics=["  simp only [ok.injEq] at h1", "  rw [← h1]", "  dsimp only at *", "  omega"],
        )
        borrow_stmt, borrow_proof = build_outcome_claim(
            "borrow_cash", borrow_root, idx,
            pre_expr="c.cash.val", post_expr="r.snapshot.cash.val", rhs_expr="c.cash.val - amount.val",
            helper_specs=[
                f"  unfold _root_.{borrow_root} at h",
                "  obtain ⟨c1, hc1, h1⟩ := SorobanLeanAeneas.ResultLemmas.bind_eq_ok h",
                "  have hdc := debit_cash_spec c amount c1 hc1",
            ],
            extra_tactics=["  simp only [ok.injEq] at h1", "  rw [← h1]", "  dsimp only at *", "  omega"],
        )
        repay_stmt, repay_proof = build_outcome_claim(
            "repay_cash", repay_root, idx,
            pre_expr="c.cash.val", post_expr="r.snapshot.cash.val",
            rhs_expr="c.cash.val + amount.val - r.overpayment.val",
            helper_specs=[
                f"  unfold _root_.{repay_root} at h",
                "  obtain ⟨c1, hc1, h1⟩ := SorobanLeanAeneas.ResultLemmas.bind_eq_ok h",
                "  obtain ⟨c2, hc2, h2⟩ := SorobanLeanAeneas.ResultLemmas.bind_eq_ok h1",
                "  have hcc := credit_cash_spec c amount c1 hc1",
                "  have hdc := debit_cash_spec c1 overpayment c2 hc2",
            ],
            extra_tactics=["  simp only [ok.injEq] at h2", "  rw [← h2]", "  dsimp only at *", "  omega"],
        )
        no_fee_stmt, no_fee_proof = build_outcome_claim(
            "withdraw_no_fee",
            withdraw_root,
            idx,
            pre_expr="c.cash.val",
            post_expr="r.snapshot.cash.val",
            rhs_expr="c.cash.val - r.actual_amount.val",
            hyps=[("hNoFee", "¬ (is_liq = true ∧ fee.val ≠ 0)")],
            helper_specs=[
                f"  unfold _root_.{withdraw_root} at h",
                "  obtain ⟨net, hnet, h1⟩ := SorobanLeanAeneas.ResultLemmas.bind_eq_ok h",
                "  obtain ⟨c1, hc1, h2⟩ := SorobanLeanAeneas.ResultLemmas.bind_eq_ok h1",
                "  have hwnf := withhold_no_fee gross is_liq fee net hnet hNoFee",
                "  have hgd := gate_and_debit_spec c net c1 hc1",
            ],
            extra_tactics=[
                "  simp only [ok.injEq] at h2",
                "  rw [← h2]",
                "  dsimp only at *",
                "  omega",
            ],
        )
        fee_stmt, fee_proof = build_outcome_claim(
            "withdraw_with_fee",
            withdraw_root,
            idx,
            pre_expr="c.cash.val",
            post_expr="r.snapshot.cash.val",
            rhs_expr="c.cash.val - r.actual_amount.val + fee.val",
            hyps=[("hFee", "is_liq = true ∧ fee.val ≠ 0")],
            helper_specs=[
                f"  unfold _root_.{withdraw_root} at h",
                "  obtain ⟨net, hnet, h1⟩ := SorobanLeanAeneas.ResultLemmas.bind_eq_ok h",
                "  obtain ⟨c1, hc1, h2⟩ := SorobanLeanAeneas.ResultLemmas.bind_eq_ok h1",
                "  have hwf := withhold_fee gross is_liq fee net hnet hFee",
                "  have hgd := gate_and_debit_spec c net c1 hc1",
            ],
            extra_tactics=[
                "  simp only [ok.injEq] at h2",
                "  rw [← h2]",
                "  dsimp only at *",
                "  omega",
            ],
        )
        base_header = (
            "import SorobanLean.ProofAudit\nimport SorobanLeanAeneas.DraftBridge\n\n"
            "open Aeneas Aeneas.Std Result ControlFlow Error\n"
            "set_option linter.unusedSimpArgs false\n\n"
            + funs_text
        )
        helper_theorems = """
namespace pool_aeneas

theorem credit_cash_spec (c : Cache) (amount : Std.I128) (c1 : Cache)
    (h : cache.credit_cash c amount = ok c1) :
    c1.cash.val = c.cash.val + amount.val := by
  unfold cache.credit_cash at h
  obtain ⟨o, ho, h1⟩ := SorobanLeanAeneas.ResultLemmas.bind_eq_ok h
  obtain ⟨i, hi, h2⟩ := SorobanLeanAeneas.ResultLemmas.bind_eq_ok h1
  have := SorobanLeanAeneas.DraftBridge.lift_eq_ok ho
  have := SorobanLeanAeneas.DraftBridge.unwrap_eq_ok hi
  subst_vars
  have := SorobanLeanAeneas.DraftBridge.checked_add_i128_val (by assumption)
  simp only [ok.injEq] at h2
  rw [← h2]
  dsimp only at *
  omega

theorem debit_cash_spec (c : Cache) (amount : Std.I128) (c1 : Cache)
    (h : cache.debit_cash c amount = ok c1) :
    c1.cash.val = c.cash.val - amount.val := by
  unfold cache.debit_cash at h
  obtain ⟨o, ho, h1⟩ := SorobanLeanAeneas.ResultLemmas.bind_eq_ok h
  obtain ⟨i, hi, h2⟩ := SorobanLeanAeneas.ResultLemmas.bind_eq_ok h1
  have := SorobanLeanAeneas.DraftBridge.lift_eq_ok ho
  have := SorobanLeanAeneas.DraftBridge.unwrap_eq_ok hi
  subst_vars
  have := SorobanLeanAeneas.DraftBridge.checked_sub_i128_val (by assumption)
  simp only [ok.injEq] at h2
  rw [← h2]
  dsimp only at *
  omega

theorem withhold_no_fee (gross : Std.I128) (is_liq : Bool) (fee net : Std.I128)
    (h : ops.withdraw.withhold_liquidation_fee gross is_liq fee = ok net)
    (hNoFee : ¬ (is_liq = true ∧ fee.val ≠ 0)) :
    net.val = gross.val := by
  unfold ops.withdraw.withhold_liquidation_fee at h
  by_cases h1 : is_liq = true
  · have hf0 : fee.val = 0 := by
      by_contra hne
      exact hNoFee ⟨h1, hne⟩
    have hf : fee = 0#i128 := IScalar.eq_of_val_eq (by simpa using hf0)
    simp only [h1, ↓reduceIte, hf, ok.injEq] at h
    subst h; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
    subst h; rfl

theorem withhold_fee (gross : Std.I128) (is_liq : Bool) (fee net : Std.I128)
    (h : ops.withdraw.withhold_liquidation_fee gross is_liq fee = ok net)
    (hFee : is_liq = true ∧ fee.val ≠ 0) :
    net.val = gross.val - fee.val := by
  unfold ops.withdraw.withhold_liquidation_fee at h
  have hf : fee ≠ 0#i128 := by
    intro heq
    apply hFee.2
    simpa using congrArg IScalar.val heq
  simp only [hFee.1, ↓reduceIte, hf] at h
  obtain ⟨o, ho, h⟩ := SorobanLeanAeneas.ResultLemmas.bind_eq_ok h
  have := SorobanLeanAeneas.DraftBridge.lift_eq_ok ho
  have := SorobanLeanAeneas.DraftBridge.unwrap_eq_ok h
  subst_vars
  have := SorobanLeanAeneas.DraftBridge.checked_sub_i128_val (by assumption)
  omega

theorem gate_and_debit_spec (c : Cache) (net : Std.I128) (c1 : Cache)
    (h : ops.withdraw.gate_and_debit c net = ok c1) :
    c1.cash.val = c.cash.val - net.val := by
  unfold ops.withdraw.gate_and_debit at h
  obtain ⟨o, ho, h1⟩ := SorobanLeanAeneas.ResultLemmas.bind_eq_ok h
  obtain ⟨i, hi, h2⟩ := SorobanLeanAeneas.ResultLemmas.bind_eq_ok h1
  have := SorobanLeanAeneas.DraftBridge.lift_eq_ok ho
  have := SorobanLeanAeneas.DraftBridge.unwrap_eq_ok hi
  subst_vars
  have := SorobanLeanAeneas.DraftBridge.checked_sub_i128_val (by assumption)
  simp only [ok.injEq] at h2
  rw [← h2]
  dsimp only at *
  omega

"""
        sig = (
            base_header
            + "\nnamespace pool_aeneas\n\n"
            + f"def supply_cash : Prop :=\n  {supply_stmt}\n\n"
            + f"def borrow_cash : Prop :=\n  {borrow_stmt}\n\n"
            + f"def repay_cash : Prop :=\n  {repay_stmt}\n\n"
            + f"def withdraw_no_fee : Prop :=\n  {no_fee_stmt}\n\n"
            + f"def withdraw_with_fee : Prop :=\n  {fee_stmt}\n\nend pool_aeneas\n"
        )
        body = (
            base_header
            + helper_theorems
            + f"theorem supply_cash : {supply_stmt} := by\n{supply_proof}\n\n"
            + f"theorem borrow_cash : {borrow_stmt} := by\n{borrow_proof}\n\n"
            + f"theorem repay_cash : {repay_stmt} := by\n{repay_proof}\n\n"
            + f"theorem withdraw_no_fee : {no_fee_stmt} := by\n{no_fee_proof}\n\n"
            + f"theorem withdraw_with_fee : {fee_stmt} := by\n{fee_proof}\n\nend pool_aeneas\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            from srbl_core.lean import signature_hashes, statement_hashes, theorem_commands
            from srbl_core.execution import run
            d = Path(tmp)
            sig_p = d / "Signatures.lean"
            sig_p.write_text(sig)
            names = [
                "pool_aeneas.supply_cash",
                "pool_aeneas.borrow_cash",
                "pool_aeneas.repay_cash",
                "pool_aeneas.withdraw_no_fee",
                "pool_aeneas.withdraw_with_fee",
            ]
            expected = signature_hashes(sig_p, names, LIBRARY, d)
            proof_p = d / "Proof.lean"
            proof_p.write_text(body + "\n" + theorem_commands(names, True) + "\n#assert_module_standard_axioms\n")
            run(["lake", "env", "lean", "--root", d, proof_p], LIBRARY, d / "Proof.log", timeout=120)
            self.assertEqual(statement_hashes(d / "Proof.log", names), expected)

    def test_verify_claims_batch(self):
        bridge = LIBRARY / "aeneas-bridge"
        if not (bridge / ".lake/build/lib/lean/SorobanLeanAeneas/ResultLemmas.olean").is_file():
            self.skipTest("aeneas-bridge not built")
        from srbl_core import funs_claims
        claims = {
            "c1": ("∀ (a b r : Std.I128), (a + b) = ok r → r.val = a.val + b.val",
                   "  intro a b r h; exact SorobanLeanAeneas.ResultLemmas.i128_add_eq_ok h"),
            "c2": ("∀ (a b r : Std.I128), (a - b) = ok r → r.val = a.val - b.val",
                   "  intro a b r h; exact SorobanLeanAeneas.ResultLemmas.i128_sub_eq_ok h"),
        }
        res = funs_claims.verify_claims_batch(claims, bridge)
        self.assertTrue(res["c1"][0])
        self.assertTrue(res["c2"][0])


if __name__ == "__main__":
    unittest.main()
