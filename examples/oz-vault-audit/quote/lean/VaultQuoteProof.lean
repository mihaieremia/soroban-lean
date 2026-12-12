import VaultQuoteAeneas
import SorobanLean.OpenZeppelin.FungibleVault
import SorobanLean.ProofAudit

open Aeneas Aeneas.Std Result
open SorobanLean.OpenZeppelin.FungibleVault

namespace VaultQuoteProof

private theorem widen (x : Std.U32) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have bound : x.val < 2 ^ 32 := x.bv.isLt
  apply Nat.mod_eq_of_lt
  change x.val < 2 ^ 64
  omega

private theorem plus_one (x : Std.U32) :
    UScalar.cast .U64 x + 1#u64 ⦃ y => y.val = x.val + 1 ⦄ := by
  have bound : x.val < 2 ^ 32 := x.bv.isLt
  apply WP.spec_mono (Std.U64.add_spec (x := UScalar.cast .U64 x) (y := 1#u64) (by
    rw [widen, Std.U64.max_eq]
    change x.val + 1 ≤ 2 ^ 64 - 1
    omega))
  intro y h
  rw [widen] at h
  exact h

/-- All u32 inputs fit after widening. The returned share count agrees with the
    integer vault model. Redemption here is a hypothetical pure model step. -/
theorem quote_spec (env : soroban_sdk_aeneas_shim.Env) (a A S : Std.U32) :
    vault_quote_aeneas.VaultQuote.quote env a A S
      ⦃ shares => (shares.val : Int) = previewDeposit A.val S.val 0 a.val ∧
        previewRedeem ((A.val : Int) + a.val) ((S.val : Int) + shares.val) 0 shares.val ≤ a.val ⦄ := by
  unfold vault_quote_aeneas.VaultQuote.quote
  simp only [lift, bind_ok]
  apply WP.spec_bind (plus_one S)
  intro supply hs
  have fits : (UScalar.cast .U64 a).val * supply.val ≤ Std.U64.max := by
    rw [widen, hs]
    have ha : a.val < 2 ^ 32 := a.bv.isLt
    have hS : S.val < 2 ^ 32 := S.bv.isLt
    apply Nat.le_trans (Nat.mul_le_mul (show a.val ≤ 2 ^ 32 - 1 by omega)
      (show S.val + 1 ≤ 2 ^ 32 by omega))
    rw [Std.U64.max_eq]
    decide
  apply WP.spec_bind (Std.U64.mul_spec (x := UScalar.cast .U64 a) (y := supply) fits)
  intro product hp
  apply WP.spec_bind (plus_one A)
  intro denominator hd
  apply WP.spec_mono (Std.U64.div_spec product (y := denominator) (by omega))
  intro shares h
  have exact_quote : (shares.val : Int) = previewDeposit A.val S.val 0 a.val := by
    rw [h, hp, widen, hs, hd]
    by_cases zero : a.val = 0 <;>
      simp [previewDeposit, zero, mulDivFloorNonneg, effectiveSupply, effectiveAssets, virtualShares]
  refine ⟨exact_quote, ?_⟩
  rw [exact_quote]
  exact deposit_then_redeem_no_free_money (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    0 (Int.natCast_nonneg _)

#assert_module_standard_axioms
end VaultQuoteProof
