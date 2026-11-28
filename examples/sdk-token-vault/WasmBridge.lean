import SdkTokenVault.Code.Funs
import SdkTokenVault.WasmProof

namespace SdkTokenVault.WasmBridge

open Aeneas.Std
open SorobanLean.Host

/-- The linked deposit publishes the extracted vault receipt after the token transfer. -/
theorem deposit_receipt_matches_source :
    LinkedArtifact.Satisfies [SdkTokenVault.Artifact.bytes, SdkTokenVault.Token.bytes] 30
      (fun registry => ∀ amount : U32, amount.val ≤ 100 →
        WP.spec (Code.receipt_total 7#u32 amount)
          (fun receipt => depositAccounting registry amount.bv receipt.bv)) := by
  obtain ⟨registry, loaded, deposits⟩ := deposit_amounts
  refine ⟨registry, loaded, ?_⟩
  intro amount withinBalance
  have fits : (7#u32).val + amount.val ≤ U32.max := by
    rw [U32.max_eq]
    change 7 + amount.val ≤ 2^32 - 1
    omega
  unfold Code.receipt_total
  apply WP.spec_mono (U32.add_bv_spec fits)
  intro receipt h
  have receiptBits : receipt.bv = 7#32 + amount.bv := h.2
  change depositAccounting registry amount.bv receipt.bv
  rw [receiptBits]
  exact deposits amount.bv withinBalance

/-- Aeneas reports overflow for the saturated receipt. The linked Wasm traps and
    retains both contracts' state. -/
theorem receipt_overflow_matches_source :
    LinkedArtifact.Satisfies [SdkTokenVault.Artifact.bytes, SdkTokenVault.Token.bytes] 30
      (fun registry =>
        Code.receipt_total 4294967295#u32 1#u32 = Result.fail .integerOverflow ∧
          receiptOverflowRollback registry) := by
  obtain ⟨registry, loaded, rollback⟩ := receipt_overflow_rolls_back
  exact ⟨registry, loaded, rfl, rollback⟩

end SdkTokenVault.WasmBridge
