import FeeSplitAeneas
import SorobanLean.ProofAudit

open Aeneas Aeneas.Std Result

namespace FeeSplitProof

/-- The extracted Rust endpoint charges exactly the capped fee. -/
theorem split_exact_fee (env : soroban_sdk_aeneas_shim.Env)
    (amount requested_fee : Std.U32) :
    fee_split_aeneas.FeeSplitContract.split env amount requested_fee
      ⦃ net charged => net.val + charged.val = amount.val ∧
          charged.val = min amount.val requested_fee.val ∧
          charged.val ≤ requested_fee.val ⦄ := by
  let fee := if requested_fee > amount then amount else requested_fee
  have cap : fee.val = min amount.val requested_fee.val := by
    unfold fee
    split <;> rename_i h
    · change requested_fee.val > amount.val at h
      omega
    · change ¬ requested_fee.val > amount.val at h
      omega
  have selected : (if requested_fee > amount then ok amount else ok requested_fee) = ok fee := by
    unfold fee
    split <;> rfl
  unfold fee_split_aeneas.FeeSplitContract.split
  simp only [selected, bind_ok]
  apply WP.spec_bind (Std.U32.sub_spec (x := amount) (y := fee) (by omega))
  intro net hNet
  simp [WP.spec_ok, WP.uncurry']
  omega

/- A model of a caller requesting a percentage fee. The multiplication and
   ceiling division use Nat. Only the call to split is extracted from Rust. -/
noncomputable def quoteBps (amount : Std.U32) (rate : Nat) : Result (Std.U32 × Std.U32) :=
  if rate ≤ 10000 then
    let requested := (amount.val * rate + 9999) / 10000
    fee_split_aeneas.FeeSplitContract.split () amount ⟨BitVec.ofNat 32 requested⟩
  else fail .assertionFailure

theorem quoteBps_invalid (amount : Std.U32) (rate : Nat) (invalid : 10000 < rate) :
    quoteBps amount rate = fail .assertionFailure := by
  simp [quoteBps, Nat.not_le.mpr invalid]

/-- At most 100%, the charge is the least integer covering the exact percentage. -/
theorem quoteBps_rounds_up (amount : Std.U32) (rate : Nat) (valid : rate ≤ 10000) :
    quoteBps amount rate
      ⦃ net charged => net.val + charged.val = amount.val ∧
          charged.val ≤ amount.val ∧
          amount.val * rate ≤ charged.val * 10000 ∧
          charged.val * 10000 < amount.val * rate + 10000 ⦄ := by
  let requested := (amount.val * rate + 9999) / 10000
  have cap : requested ≤ amount.val := by
    have := Nat.mul_le_mul_left amount.val valid
    unfold requested
    omega
  have bound : amount.val < 2 ^ 32 := amount.bv.isLt
  have fits : (⟨BitVec.ofNat 32 requested⟩ : Std.U32).val = requested := by
    change (BitVec.ofNat 32 requested).toNat = requested
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [quoteBps, ite_eq_left valid]
  apply WP.spec_mono (split_exact_fee () amount ⟨BitVec.ofNat 32 requested⟩)
  rintro ⟨net, charged⟩ h
  simp only [WP.uncurry', fits, Nat.min_eq_right cap] at h ⊢
  unfold requested at h
  omega

#assert_module_standard_axioms

end FeeSplitProof
