import NativeBudget.Code.Funs
import SorobanLean.Host.Budget

namespace NativeBudget.Bridge

open Aeneas.Std
open Code.budget.model
open Code.budget.dimension (BudgetDimension)
open SorobanLean.Host.Budget

private def toWord (x : U64) : UInt64 := ⟨x.bv⟩

private def fromWord (x : UInt64) : U64 := ⟨x.toBitVec⟩

private theorem fromWord_toWord (x : U64) : fromWord (toWord x) = x := by
  cases x
  rfl

private theorem toWord_fromWord (x : UInt64) : toWord (fromWord x) = x := by
  cases x
  rfl

private theorem eq_of_bits {x y : U64} (bits : x.bv = y.bv) : x = y := by
  cases x
  cases y
  congr

private theorem mul_matches (x y : U64) :
    core.num.U64.saturating_mul x y = .ok (fromWord (satMul (toWord x) (toWord y))) := by
  have checked := U64.checked_mul_bv_spec x y
  have sat := satMul_spec (toWord x) (toWord y)
  change (satMul (toWord x) (toWord y)).toNat = min (x.val * y.val) maxU64 at sat
  rw [core.num.U64.saturating_mul]
  cases product : U64.checked_mul x y with
  | none =>
    rw [product, U64.max_eq] at checked
    have bound : maxU64 ≤ x.val * y.val := Nat.le_of_lt checked
    rw [Nat.min_eq_right bound] at sat
    congr 1
    apply eq_of_bits
    change (18446744073709551615#u64).bv = (satMul (toWord x) (toWord y)).toBitVec
    exact BitVec.toNat_inj.mp sat.symm
  | some z =>
    rw [product, U64.max_eq] at checked
    obtain ⟨bound, value, _⟩ := checked
    rw [Nat.min_eq_left (show x.val * y.val ≤ maxU64 from bound)] at sat
    congr 1
    apply eq_of_bits
    change z.bv = (satMul (toWord x) (toWord y)).toBitVec
    exact BitVec.toNat_inj.mp (value.trans sat.symm)

private theorem add_matches (x y : U64) :
    core.num.U64.saturating_add x y = fromWord (satAdd (toWord x) (toWord y)) := by
  unfold core.num.U64.saturating_add UScalar.saturating_add
  apply eq_of_bits
  change BitVec.ofNat 64 (min (UScalar.max .U64) (x.val + y.val)) =
    (satAdd (toWord x) (toWord y)).toBitVec
  rw [UScalar.max_UScalarTy_U64_eq, satAdd, UInt64.toBitVec_ofNat', show U64.max = maxU64 from U64.max_eq,
    Nat.min_comm]
  rfl

theorem from_unscaled_u64_spec (x : U64) :
    ScaledU64.from_unscaled_u64 x = .ok (fromWord (satMul (toWord x) 128)) := by
  have scale : COST_MODEL_LIN_TERM_SCALE = .ok (128#u64) := by
    rw [COST_MODEL_LIN_TERM_SCALE, COST_MODEL_LIN_TERM_SCALE_BITS]
    rfl
  rw [ScaledU64.from_unscaled_u64, scale, bind_ok, mul_matches, bind_ok]
  rfl

theorem unscale_spec (x : ScaledU64) :
    ScaledU64.unscale x = .ok (fromWord (toWord x / 128)) := by
  rw [ScaledU64.unscale, COST_MODEL_LIN_TERM_SCALE_BITS]
  change Result.ok (⟨x.bv.ushiftRight 7⟩ : U64) = _
  congr 1
  apply eq_of_bits
  change x.bv.ushiftRight 7 = (toWord x / 128).toBitVec
  apply BitVec.toNat_inj.mp
  change (x.bv >>> 7).toNat = (toWord x / 128).toBitVec.toNat
  rw [BitVec.toNat_ushiftRight]
  change x.val >>> 7 = (toWord x / 128).toNat
  rw [UInt64.toNat_div, Nat.shiftRight_eq_div_pow]
  rfl

theorem is_zero_spec (x : ScaledU64) :
    ScaledU64.is_zero x = .ok (decide (toWord x = 0)) := by
  change Result.ok (decide (x = 0#u64)) = _
  have zero : x = 0#u64 ↔ toWord x = 0 := by
    constructor
    · intro h
      rw [h]
      rfl
    · intro h
      exact (fromWord_toWord x).symm.trans (congrArg fromWord h)
  by_cases isZero : toWord x = 0
  · rw [decide_eq_true (zero.mpr isZero), decide_eq_true isZero]
  · rw [decide_eq_false (fun h => isZero (zero.mp h)), decide_eq_false isZero]

theorem saturating_mul_spec (x : ScaledU64) (y : U64) :
    ScaledU64.saturating_mul x y = .ok (fromWord (satMul (toWord x) (toWord y))) := by
  rw [ScaledU64.saturating_mul, mul_matches, bind_ok]

/-- The fixed-point division helper returns zero for a zero divisor. -/
theorem safe_div_spec (x : ScaledU64) (y : U64) :
    ScaledU64.safe_div x y = .ok (fromWord (toWord x / toWord y)) := by
  have checked := U64.checked_div_bv_spec x y
  rw [ScaledU64.safe_div]
  cases divided : U64.checked_div x y with
  | none =>
    rw [divided] at checked
    simp only [lift, bind_ok]
    congr 1
    apply eq_of_bits
    change (0#u64).bv = (toWord x / toWord y).toBitVec
    apply BitVec.toNat_inj.mp
    change 0 = (toWord x / toWord y).toNat
    rw [UInt64.toNat_div]
    change 0 = x.val / y.val
    simp [checked]
  | some q =>
    rw [divided] at checked
    simp only [lift, bind_ok]
    obtain ⟨_, _, bits⟩ := checked
    congr 1
    exact eq_of_bits bits

/-- For every coefficient, iteration count and optional input, the translated
host method returns the same word as the budget cost model. -/
theorem evaluate_matches_host (cost : MeteredCostComponent) (iterations : U64)
    (input : Option U64) :
    MeteredCostComponent.Insts.Soroban_env_hostBudgetModelHostCostModel.evaluate cost iterations input =
      .ok (.Ok (fromWord (evaluate ⟨toWord cost.const_term, toWord cost.lin_term⟩
        (toWord iterations) (input.map toWord)))) := by
  rw [MeteredCostComponent.Insts.Soroban_env_hostBudgetModelHostCostModel.evaluate, mul_matches, bind_ok]
  cases input with
  | none => rfl
  | some input =>
    simp only [is_zero_spec, bind_ok, Option.map_some]
    by_cases zero : toWord cost.lin_term = 0
    · have mul_zero (x : UInt64) : satMul 0 x = 0 := by
        simp [satMul]
      have add_zero (x : UInt64) : satAdd x 0 = x := by
        apply UInt64.toNat_inj.mp
        rw [satAdd_spec]
        have bounds : x.toNat ≤ maxU64 := by
          have := x.toBitVec.isLt
          change x.toNat < 2^64 at this
          unfold maxU64
          omega
        simp only [UInt64.toNat_zero, Nat.add_zero, Nat.min_eq_left bounds]
      simp [zero, evaluate, mul_zero, add_zero]
    · simp only [zero, decide_false, Bool.false_eq_true, ite_false, saturating_mul_spec,
        bind_ok, unscale_spec, lift, add_matches, toWord_fromWord, evaluate]

private theorem sub_matches (x y : U64) :
    core.num.U64.saturating_sub x y = fromWord (UInt64.ofNat (x.val - y.val)) := by
  unfold core.num.U64.saturating_sub UScalar.saturating_sub
  simp only [Nat.zero_le, max_eq_right]
  rfl

/-- Available budget saturates at zero when the net usage exceeds the limit. -/
theorem get_remaining_spec (dimension : BudgetDimension) :
    BudgetDimension.get_remaining dimension =
      .ok (fromWord (UInt64.ofNat (dimension.limit.val - dimension.net_count.val))) := by
  rw [BudgetDimension.get_remaining, sub_matches]

/-- A refund subtracts from net usage and preserves every other field,
including the peak and the shadow usage. -/
theorem refund_spec (dimension : BudgetDimension) (amount : U64) :
    BudgetDimension.refund dimension amount = .ok {
      dimension with net_count := fromWord (UInt64.ofNat (dimension.net_count.val - amount.val)) } := by
  rw [BudgetDimension.refund, sub_matches, lift, bind_ok]

end NativeBudget.Bridge
