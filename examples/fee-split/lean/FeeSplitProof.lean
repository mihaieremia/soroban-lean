import FeeSplitAeneas
import SorobanLean.ProofAudit

open Aeneas Aeneas.Std Result

namespace FeeSplitProof

/-- The extracted Rust endpoint always returns a conserved split. -/
theorem split_conserves (env : soroban_sdk_aeneas_shim.Env)
    (amount requested_fee : Std.U32) :
    fee_split_aeneas.FeeSplitContract.split env amount requested_fee
      ⦃ net charged => net.val + charged.val = amount.val ∧
          charged.val ≤ amount.val ∧
          charged.val ≤ requested_fee.val ⦄ := by
  unfold fee_split_aeneas.FeeSplitContract.split
  by_cases hHigh : requested_fee > amount
  · simp only [ite_eq_left hHigh, bind_ok]
    have hHighVal : amount.val < requested_fee.val := by
      change requested_fee.val > amount.val at hHigh
      omega
    apply WP.spec_bind (Std.U32.sub_spec (x := amount) (y := amount)
      (Nat.le_refl _))
    intro net hNet
    simp [WP.spec_ok, WP.uncurry']
    omega
  · simp only [ite_eq_right hHigh, bind_ok]
    have hLe : requested_fee.val ≤ amount.val := by
      change ¬ requested_fee.val > amount.val at hHigh
      omega
    apply WP.spec_bind (Std.U32.sub_spec (x := amount)
      (y := requested_fee) hLe)
    intro net hNet
    simp [WP.spec_ok, WP.uncurry']
    omega

#assert_module_standard_axioms

end FeeSplitProof
