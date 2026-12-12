import FeeSplitAeneas
import SorobanLean.ProofAudit

open Aeneas Aeneas.Std Result

/-- Intentionally weaker calibration property on the reverse fixture. -/
theorem sum_only (env : soroban_sdk_aeneas_shim.Env) (amount request : Std.U32) :
    fee_split_aeneas.FeeSplitContract.split env amount request
      ⦃ net charged => net.val + charged.val = amount.val ⦄ := by
  let fee := if request > amount then amount else request
  have fits : fee.val ≤ amount.val := by
    unfold fee
    split
    · exact Nat.le_refl _
    · rename_i h
      change ¬ request.val > amount.val at h
      omega
  have selected : (if request > amount then ok amount else ok request) = ok fee := by
    unfold fee
    split <;> rfl
  unfold fee_split_aeneas.FeeSplitContract.split
  simp only [selected, bind_ok]
  split <;> apply WP.spec_bind (Std.U32.sub_spec (x := amount) (y := fee) fits) <;>
    intro net hNet <;> simp [WP.spec_ok, WP.uncurry'] <;> omega

#audit_local_soroban_theorem sum_only
#emit_soroban_theorem_type sum_only
#assert_module_standard_axioms
