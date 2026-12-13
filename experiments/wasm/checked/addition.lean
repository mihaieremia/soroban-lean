import ContractAeneas.Funs
import Exports

open Aeneas Aeneas.Std Result CheckedExports
open SorobanLean.Wasm.CheckedArithmetic (encode)

theorem formula_correspondence (env : soroban_sdk_aeneas_shim.Env) (x y : Std.U32)
    (bound : min x.val y.val + x.val ≤ Std.U32.max) :
    quota_policy_srbl_audit.Quota.allowed env x y ⦃ r =>
      invoke .addition formula (encode x.bv) (encode y.bv) = some (.returned (encode r.bv)) ∧
      r.val = min x.val y.val + x.val ⦄ := by
  have source : quota_policy_srbl_audit.Quota.allowed env x y ⦃ r =>
      r.val = min x.val y.val + x.val ⦄ := by
    unfold quota_policy_srbl_audit.Quota.allowed
    repeat' first | split | simp only [bind_ok] | step
    all_goals scalar_tac
  apply WP.spec_mono source
  intro r h
  refine ⟨?_, h⟩
  rw [addition_correct]
  have min_nat : (min x.bv y.bv).toNat = min x.val y.val := by
    change (min x.bv y.bv).toNat = min x.bv.toNat y.bv.toNat
    simp only [BitVec.min_def, BitVec.le_def, Nat.min_def]
    split <;> rfl
  have ok : (min x.bv y.bv).toNat + x.bv.toNat < 2^32 := by
    rw [min_nat]
    change min x.val y.val + x.val < 4294967296
    scalar_tac
  have result : min x.bv y.bv + x.bv = r.bv := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt ok, min_nat]
    exact h.symm
  rw [ite_eq_right (Nat.not_le_of_lt ok), result]

#assert_module_standard_axioms
