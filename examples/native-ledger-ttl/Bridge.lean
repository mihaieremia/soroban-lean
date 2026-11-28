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

private theorem checked_add_ttl (sequence ttl : U32) :
    Aeneas.Std.Result.ok (U32.checked_add sequence (core.num.U32.saturating_sub ttl 1#u32)) =
      .ok ((checkedLiveUntilLedger sequence.bv ttl.bv).map fun bits => (⟨bits⟩ : U32)) := by
  let offset := core.num.U32.saturating_sub ttl 1#u32
  have offsetVal : offset.val = ttl.val - 1 := saturating_sub_one _
  have checked := U32.checked_add_bv_spec sequence offset
  cases added : U32.checked_add sequence offset with
  | none =>
    rw [added] at checked
    have overflow : 2^32 ≤ sequence.val + (ttl.val - 1) := by
      rw [offsetVal, U32.max_eq] at checked
      omega
    simpa [checkedLiveUntilLedger, show ¬
      sequence.bv.toNat + (ttl.bv.toNat - 1) < 2^32 from
      Nat.not_lt.mpr overflow]
  | some result =>
    rw [added] at checked
    obtain ⟨inBounds, exactSum, _⟩ := checked
    rw [offsetVal, U32.max_eq] at inBounds
    have fits : sequence.bv.toNat + (ttl.bv.toNat - 1) < 2^32 := by
      change sequence.val + (ttl.val - 1) < 2^32
      omega
    have exactBits : result.bv =
        BitVec.ofNat 32 (sequence.bv.toNat + (ttl.bv.toNat - 1)) := by
      change result.bv = BitVec.ofNat 32 (sequence.val + (ttl.val - 1))
      rw [← U32.BitVec_ofNat_val result, exactSum, offsetVal]
    simp only [checkedLiveUntilLedger, ite_eq_left fits, Option.map_some]
    cases result
    cases exactBits
    rfl

/-- The translated maximum includes the current ledger and uses checked addition. -/
theorem max_live_until_matches_host (ledger : Code.ledger_info.LedgerInfo) :
    Code.ledger_info.LedgerInfo.max_live_until_ledger_checked ledger =
      .ok ((checkedLiveUntilLedger ledger.sequence_number.bv ledger.max_entry_ttl.bv).map
        fun bits => (⟨bits⟩ : U32)) := by
  change Aeneas.Std.bind (.ok (core.num.U32.saturating_sub ledger.max_entry_ttl 1#u32))
    (fun offset => .ok (U32.checked_add ledger.sequence_number offset)) = _
  rw [bind_ok]
  exact checked_add_ttl ledger.sequence_number ledger.max_entry_ttl

open Code.stellar_xdr.generated.contract_data_durability (ContractDataDurability)

def minEntryTtl (ledger : Code.ledger_info.LedgerInfo) : ContractDataDurability → U32
  | .Temporary => ledger.min_temp_entry_ttl
  | .Persistent => ledger.min_persistent_entry_ttl

/-- Both native minimum deadlines use the configured durability's TTL.
    The equality holds even for a zero TTL or an overflowing sum. -/
theorem min_live_until_matches_host (ledger : Code.ledger_info.LedgerInfo)
    (durability : ContractDataDurability) :
    Code.ledger_info.LedgerInfo.min_live_until_ledger_checked ledger durability =
      .ok ((checkedLiveUntilLedger ledger.sequence_number.bv (minEntryTtl ledger durability).bv).map
        fun bits => (⟨bits⟩ : U32)) := by
  cases durability
  · change Aeneas.Std.bind (.ok ledger.min_temp_entry_ttl)
      (fun ttl => Aeneas.Std.bind (.ok (core.num.U32.saturating_sub ttl 1#u32))
        (fun offset => .ok (U32.checked_add ledger.sequence_number offset))) = _
    simp only [bind_ok]
    exact checked_add_ttl ledger.sequence_number ledger.min_temp_entry_ttl
  · change Aeneas.Std.bind (.ok ledger.min_persistent_entry_ttl)
      (fun ttl => Aeneas.Std.bind (.ok (core.num.U32.saturating_sub ttl 1#u32))
        (fun offset => .ok (U32.checked_add ledger.sequence_number offset))) = _
    simp only [bind_ok]
    exact checked_add_ttl ledger.sequence_number ledger.min_persistent_entry_ttl

end NativeLedgerTtl.Bridge
