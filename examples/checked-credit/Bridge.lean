import CreditProof.Code.Funs
import SorobanLean.Host.Math

namespace CreditProof.Bridge

open Aeneas.Std
open SorobanLean.Host.Math

/-- On the U64 success domain, the extracted Rust function and the decoded
    Soroban U256 addition model agree on the mathematical balance. -/
theorem credit_amount_matches_host (balance amount : U64)
    (fits : balance.val + amount.val ≤ U64.max) :
    WP.spec (Code.credit_amount balance amount) fun result =>
      (u256_add (BitVec.ofNat 256 balance.val) (BitVec.ofNat 256 amount.val)).map
        BitVec.toNat = .ok result.val := by
  unfold Code.credit_amount
  apply WP.spec_mono (U64.add_spec fits)
  intro result result_eq
  change result.val = balance.val + amount.val at result_eq
  have balanceFits : balance.val < 2^256 := by
    have := U64.lt_succ_max balance
    omega
  have amountFits : amount.val < 2^256 := by
    have := U64.lt_succ_max amount
    omega
  have sumFits : balance.val + amount.val < 2^256 := by
    rw [U64.max_eq] at fits
    omega
  rw [u256_add_spec]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt balanceFits, Nat.mod_eq_of_lt amountFits]
  simp only [unsignedRange, ite_eq_left sumFits, arithmeticResult, result_eq]

end CreditProof.Bridge
