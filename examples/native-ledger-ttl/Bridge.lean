import NativeLedgerTtl.Code.Funs
import SorobanLean.Host.LedgerContext

namespace NativeLedgerTtl.Bridge

open Aeneas.Std
open SorobanLean.Host.LedgerContext

private theorem saturating_sub_one (value : U32) :
    (core.num.U32.saturating_sub value 1#u32).val = value.val - 1 := by
  have bound : value.val - 1 < 2^32 := by
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) value.bv.isLt
  change (BitVec.ofNat 32 (max 0 (value.val - 1))).toNat = value.val - 1
  simp only [Nat.zero_le, max_eq_right, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

/-- The translated native ledger deadline agrees with the host model on every
    sequence and TTL, including overflowing additions and a zero TTL. -/
theorem max_live_until_matches_host (ledger : Code.ledger_info.LedgerInfo) :
    Code.ledger_info.LedgerInfo.max_live_until_ledger_checked ledger =
      .ok ((checkedLiveUntilLedger ledger.sequence_number.bv ledger.max_entry_ttl.bv).map
        fun bits => (⟨bits⟩ : U32)) := by
  let offset := core.num.U32.saturating_sub ledger.max_entry_ttl 1#u32
  have offsetVal : offset.val = ledger.max_entry_ttl.val - 1 := saturating_sub_one _
  have checked := U32.checked_add_bv_spec ledger.sequence_number offset
  change Aeneas.Std.bind (.ok offset) (fun n => .ok (U32.checked_add ledger.sequence_number n)) = _
  rw [bind_ok]
  cases added : U32.checked_add ledger.sequence_number offset with
  | none =>
    rw [added] at checked
    have overflow : 2^32 ≤ ledger.sequence_number.val + (ledger.max_entry_ttl.val - 1) := by
      rw [offsetVal, U32.max_eq] at checked
      omega
    simpa [checkedLiveUntilLedger, show ¬
      ledger.sequence_number.bv.toNat + (ledger.max_entry_ttl.bv.toNat - 1) < 2^32 from
      Nat.not_lt.mpr overflow]
  | some result =>
    rw [added] at checked
    obtain ⟨inBounds, exactSum, _⟩ := checked
    rw [offsetVal, U32.max_eq] at inBounds
    have fits : ledger.sequence_number.bv.toNat + (ledger.max_entry_ttl.bv.toNat - 1) < 2^32 := by
      change ledger.sequence_number.val + (ledger.max_entry_ttl.val - 1) < 2^32
      omega
    have exactBits : result.bv =
        BitVec.ofNat 32 (ledger.sequence_number.bv.toNat + (ledger.max_entry_ttl.bv.toNat - 1)) := by
      change result.bv = BitVec.ofNat 32 (ledger.sequence_number.val + (ledger.max_entry_ttl.val - 1))
      rw [← U32.BitVec_ofNat_val result, exactSum, offsetVal]
    simp only [checkedLiveUntilLedger, ite_eq_left fits, Option.map_some]
    cases result
    cases exactBits
    rfl

end NativeLedgerTtl.Bridge
