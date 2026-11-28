import CreditProof.Code.Funs
import CreditProof.WasmProof

namespace CreditProof.WasmBridge

open Aeneas.Std
open SorobanLean.Wasm

private theorem sourceOverflow (balance amount : U64)
    (overflow : ¬ balance.val + amount.val < 2^64) :
    Code.credit_amount balance amount = Result.fail .integerOverflow := by
  change UScalar.tryMk .U64 (balance.val + amount.val) = _
  have outside : ¬ (UScalar.check_bounds .U64 (balance.val + amount.val) = true) := by
    rw [UScalar.check_bounds_eq_inBounds]
    exact overflow
  simp only [UScalar.tryMk, UScalar.tryMkOpt, dite_eq_right outside, Result.ofOption]

/-- On every U64 input, the exact artifact agrees with the translated Rust
    function on the returned bits and traps on the source overflow outcome. -/
theorem credit_amount_matches_wasm : Artifact.Satisfies CreditProof.Artifact.bytes 30
    (fun core => ∀ balance amount : U64,
      match (Code.credit_amount balance amount).match with
      | .ok result => WasmProof.credit core balance.bv amount.bv = .ok result.bv
      | .vis (.fail .integerOverflow) _ =>
        WasmProof.credit core balance.bv amount.bv = .error .unreachable
      | _ => False) := by
  obtain ⟨loaded, correct⟩ := WasmProof.credit_correct
  refine ⟨loaded, ?_⟩
  intro balance amount
  have wasm := correct balance.bv amount.bv
  change WasmProof.credit loaded.core balance.bv amount.bv =
    (if balance.val + amount.val < 2^64 then .ok (balance.bv + amount.bv)
      else .error .unreachable) at wasm
  by_cases fits : balance.val + amount.val < 2^64
  · have bound : balance.val + amount.val ≤ U64.max := by rw [U64.max_eq]; omega
    have computed : WP.spec (Code.credit_amount balance amount)
        (fun result => result.val = balance.val + amount.val ∧
          result.bv = balance.bv + amount.bv) := U64.add_bv_spec bound
    cases returned : Code.credit_amount balance amount using Result.cases with
    | ret result =>
      simp only [returned, WP.spec_ok] at computed
      simpa only [Result.match.ok, ite_eq_left fits, computed.2] using wasm
    | vis effect next => simp [returned] at computed
    | div => simp [returned] at computed
  · rw [sourceOverflow balance amount fits, Result.match.fail]
    simpa only [ite_eq_right fits] using wasm

end CreditProof.WasmBridge
