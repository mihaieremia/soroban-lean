import ContractAeneas.Funs
import Exports

open Aeneas Aeneas.Std Result CheckedExports
open SorobanLean.Wasm.CheckedArithmetic (encode)

/-- Each successful extracted call agrees with the checked Wasm return.
    Reapplying that export to the result leaves it unchanged. -/
theorem quota_correspondence (env : soroban_sdk_aeneas_shim.Env) (demand limit : Std.U32) :
    quota_policy_srbl_audit.Quota.allowed env demand limit ⦃ r =>
      invoke .minimum quota (encode demand.bv) (encode limit.bv) = some (.returned (encode r.bv)) ∧
      r.val ≤ limit.val ∧
      invoke .minimum quota (encode r.bv) (encode limit.bv) = some (.returned (encode r.bv)) ⦄ := by
  unfold quota_policy_srbl_audit.Quota.allowed
  split
  · have h : ¬ demand.val ≤ limit.val := by
      scalar_tac
    simp [WP.spec_ok, quota_correct, BitVec.min_def, BitVec.le_def, h]
  · have h : demand.val ≤ limit.val := by
      scalar_tac
    simp [WP.spec_ok, quota_correct, BitVec.min_def, BitVec.le_def, h]

#assert_module_standard_axioms
