import SorobanLean.Host.LedgerContext

/-!
Decoded-value models of the ledger getters in `soroban-sdk` 29.0.1.
An error records a failed host call on the path through `unwrap_infallible`.
Guest encoding and metering belong to the execution model.
-/

namespace SorobanLean.SDK

open SorobanLean.Host

namespace Ledger

abbrev Info := LedgerContext.Info
abbrev Error := LedgerContext.Error

def protocol_version (info : Option Info) : Except Error UInt32 :=
  (LedgerContext.getLedgerVersion info).map UInt32.ofBitVec

def sequence (info : Option Info) : Except Error UInt32 :=
  (LedgerContext.getLedgerSequence info).map UInt32.ofBitVec

def timestamp (info : Option Info) : Except Error UInt64 :=
  (LedgerContext.getLedgerTimestamp info).map UInt64.ofBitVec

def max_live_until_ledger (info : Option Info) : Except Error UInt32 :=
  (LedgerContext.getMaxLiveUntilLedger info).map UInt32.ofBitVec

/-- The typed network identifier returned through the SDK's `BytesN<32>` wrapper. -/
def network_id (info : Option Info) : Except Error LedgerContext.NetworkId :=
  match info with
  | some ledger => .ok ledger.networkId
  | none => .error .internalError

/-- The unchecked SDK wrapper preserves the complete byte payload of the host object. -/
theorem network_id_matches_host (info : Option Info) :
    (network_id info).map (fun id => ByteArray.mk id.toArray) =
      LedgerContext.getLedgerNetworkId info := by
  cases info <;> rfl

end Ledger

namespace Env

abbrev current_contract_address := LedgerContext.getCurrentContractAddress

end Env

namespace Storage

/-- `Storage::max_ttl` subtracts the current ledger from the host's inclusive deadline. -/
def max_ttl (info : Option Ledger.Info) : Except Ledger.Error UInt32 := do
  let current ← Ledger.sequence info
  let deadline ← Ledger.max_live_until_ledger info
  return UInt32.ofNat (deadline.toNat - current.toNat)

theorem max_ttl_of_host_deadline (info : Ledger.Info) (deadline : BitVec 32)
    (host : LedgerContext.getMaxLiveUntilLedger (some info) = .ok deadline) :
    max_ttl (some info) = .ok (UInt32.ofNat (info.maxEntryTtl.toNat - 1)) := by
  have deadline_eq := (LedgerContext.max_live_until_ledger_ok_iff _ _).mp host
  have residual : deadline.toNat - info.sequence.toNat = info.maxEntryTtl.toNat - 1 := by
    omega
  simp [max_ttl, Ledger.sequence, Ledger.max_live_until_ledger, LedgerContext.ledger_sequence,
    host, Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure, residual]

theorem max_ttl_spec (info : Ledger.Info) :
    max_ttl (some info) =
      if info.sequence.toNat + (info.maxEntryTtl.toNat - 1) < 2^32 then
        .ok (UInt32.ofNat (info.maxEntryTtl.toNat - 1))
      else .error .internalError := by
  let limit := info.sequence.toNat + (info.maxEntryTtl.toNat - 1)
  change _ = if limit < 2^32 then _ else _
  by_cases fits : limit < 2^32
  · rw [ite_eq_left fits]
    apply max_ttl_of_host_deadline info (BitVec.ofNat 32 limit)
    apply (LedgerContext.max_live_until_ledger_ok_iff _ _).mpr
    exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt fits)
  · rw [ite_eq_right fits]
    have host := (LedgerContext.max_live_until_ledger_overflow_iff info).mpr
      (Nat.le_of_not_gt fits)
    simp [max_ttl, Ledger.sequence, Ledger.max_live_until_ledger, LedgerContext.ledger_sequence,
      host, Except.map, Bind.bind, Except.bind]

theorem max_ttl_missing_info : max_ttl none = .error .internalError :=
  rfl

theorem max_ttl_overflow_iff (info : Ledger.Info) :
    max_ttl (some info) = .error .internalError ↔
      2^32 ≤ info.sequence.toNat + (info.maxEntryTtl.toNat - 1) := by
  by_cases fits : info.sequence.toNat + (info.maxEntryTtl.toNat - 1) < 2^32
  · simp [max_ttl_spec, fits, Nat.not_le_of_lt fits]
  · simp [max_ttl_spec, fits, Nat.le_of_not_gt fits]

theorem max_ttl_small (info : Ledger.Info) (small : info.maxEntryTtl.toNat ≤ 1) :
    max_ttl (some info) = .ok 0 := by
  rw [max_ttl_of_host_deadline info _ (LedgerContext.max_live_until_ledger_small_ttl info small),
    Nat.sub_eq_zero_of_le small]
  rfl

theorem max_ttl_toNat (info : Ledger.Info) (ttl : UInt32)
    (result : max_ttl (some info) = .ok ttl) : ttl.toNat = info.maxEntryTtl.toNat - 1 := by
  rw [max_ttl_spec] at result
  split at result
  · rw [← Except.ok.inj result]
    exact UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.sub_le _ _) info.maxEntryTtl.isLt)
  · contradiction

/-- An extension within the SDK's TTL limit stays within the host's deadline. -/
theorem within_max_ttl_iff (info : Ledger.Info) (extension ttl : UInt32) (deadline : BitVec 32)
    (result : max_ttl (some info) = .ok ttl)
    (host : LedgerContext.getMaxLiveUntilLedger (some info) = .ok deadline) :
    extension.toNat ≤ ttl.toNat ↔ info.sequence.toNat + extension.toNat ≤ deadline.toNat := by
  rw [max_ttl_toNat info ttl result, (LedgerContext.max_live_until_ledger_ok_iff _ _).mp host]
  omega

end Storage

end SorobanLean.SDK
