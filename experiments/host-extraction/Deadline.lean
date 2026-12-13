import Ledger
import SorobanLean.Host.LedgerImport
import SorobanLean.ProofAudit

namespace Deadline
open Aeneas Aeneas.Std srbl_host30 SorobanLean.Host.LedgerContext
open srbl_host30.soroban_env_host.ledger_info
open srbl_host30.stellar_xdr.generated.contract_data_durability

private theorem deadline (seq ttl : U32) :
    (U32.checked_add seq (core.num.U32.saturating_sub ttl 1#u32)).map UScalar.bv =
      checkedLiveUntilLedger seq.bv ttl.bv := by
  let delta := core.num.U32.saturating_sub ttl 1#u32
  have hd : delta.val = ttl.bv.toNat - 1 := by
    change (BitVec.ofNat 32 (max 0 (ttl.bv.toNat - 1))).toNat = _
    rw [BitVec.toNat_ofNat, Nat.zero_max, Nat.mod_eq_of_lt]
    have h : ttl.bv.toNat < 2 ^ 32 := ttl.bv.isLt
    omega
  have h := core.num.checked_add_UScalar_bv_spec seq delta
  have bound : UScalar.max .U32 = 2^32 - 1 := by rw [UScalar.max]; rfl
  change (core.num.checked_add_UScalar seq delta).map UScalar.bv = _
  cases hx : core.num.checked_add_UScalar seq delta with
  | none =>
    rw [hx] at h
    change UScalar.max .U32 < seq.bv.toNat + delta.val at h
    rw [bound, hd] at h
    exact ((checked_live_until_ledger_none_iff _ _).mpr (by omega)).symm
  | some z =>
    rw [hx] at h
    apply Eq.symm
    apply (checked_live_until_ledger_ok_iff _ _ _).mpr
    rw [← hd]
    exact h.2.1

def encode (x : BitVec 32) : U32 := ⟨x⟩

private theorem as_scalar (seq ttl : U32) :
    U32.checked_add seq (core.num.U32.saturating_sub ttl 1#u32) =
      (checkedLiveUntilLedger seq.bv ttl.bv).map encode := by
  rw [← deadline]
  cases U32.checked_add seq (core.num.U32.saturating_sub ttl 1#u32) <;> rfl

theorem max_checked (info : LedgerInfo) :
    info.max_live_until_ledger_checked =
      .ok ((checkedLiveUntilLedger info.sequence_number.bv info.max_entry_ttl.bv).map encode) := by
  simp only [LedgerInfo.max_live_until_ledger_checked, lift, bind_ok, as_scalar]

theorem min_checked (info : LedgerInfo) (kind : ContractDataDurability) :
    info.min_live_until_ledger_checked kind =
      .ok ((checkedLiveUntilLedger info.sequence_number.bv
        (match kind with
        | .Temporary => info.min_temp_entry_ttl.bv
        | .Persistent => info.min_persistent_entry_ttl.bv)).map encode) := by
  cases kind <;> simp only [LedgerInfo.min_live_until_ledger_checked, lift, bind_ok, as_scalar]

/-- Classify an overflowing deadline as an internal error, as in the
decoded getter. Sequence and TTL must match the supplied host record. -/
theorem max_getter (info : LedgerInfo) (ctx : Info)
    (sequence : ctx.sequence = info.sequence_number.bv)
    (ttl : ctx.maxEntryTtl = info.max_entry_ttl.bv) :
    (do
      let d ← info.max_live_until_ledger_checked
      Result.ok (match d with
       | some v => Except.ok v.bv
       | none => Except.error Error.internalError)) =
       .ok (getMaxLiveUntilLedger (some ctx)) := by
  simp only [max_checked, getMaxLiveUntilLedger, sequence, ttl]
  apply bind_ok _ _ |>.trans
  cases checkedLiveUntilLedger info.sequence_number.bv info.max_entry_ttl.bv <;> rfl

open SorobanLean.Host

/-- Connect the extracted Rust result to the successful guest word under
the modeled metering policy of import x.8. -/
theorem import_success (info : LedgerInfo) (ctx : Info)
    (sequence : ctx.sequence = info.sequence_number.bv)
    (ttl : ctx.maxEntryTtl = info.max_entry_ttl.bv)
    (rates : Meter.Schedule) (fuel : UInt64) (s : Budget.State) (bits : BitVec 32) :
    (LedgerImport.invoke ctx rates fuel s).1 = .ok (Value.fromU32 bits) ↔
      Meter.Fits s ((Meter.maxLiveUntil ctx).trace rates fuel) ∧
      info.max_live_until_ledger_checked = .ok (some (encode bits)) := by
  rw [LedgerImport.success_iff, sequence, ttl, max_checked, Result.ok.injEq]
  have injective : Function.Injective encode := fun _ _ h => congrArg UScalar.bv h
  cases checkedLiveUntilLedger info.sequence_number.bv info.max_entry_ttl.bv <;>
    simp [injective.eq_iff]

theorem import_error (info : LedgerInfo) (ctx : Info)
    (sequence : ctx.sequence = info.sequence_number.bv)
    (ttl : ctx.maxEntryTtl = info.max_entry_ttl.bv)
    (rates : Meter.Schedule) (fuel : UInt64) (s : Budget.State) (e : HostError) :
    (LedgerImport.invoke ctx rates fuel s).1 = .error e ↔
      (Budget.run s ((Meter.maxLiveUntil ctx).trace rates fuel)).1 = .error e ∨
      (Meter.Fits s ((Meter.maxLiveUntil ctx).trace rates fuel) ∧
       info.max_live_until_ledger_checked = .ok none ∧
       e = .hostError 2 7) := by
  rw [LedgerImport.error_iff, sequence, ttl, max_checked, Result.ok.injEq]
  cases checkedLiveUntilLedger info.sequence_number.bv info.max_entry_ttl.bv <;> simp

theorem sdk_from_extraction (info : LedgerInfo) (ctx : Info)
    (sequence : ctx.sequence = info.sequence_number.bv)
    (ttl : ctx.maxEntryTtl = info.max_entry_ttl.bv)
    (rates : Meter.Schedule) (fuel : UInt64) (s : Budget.State) (bits : BitVec 32)
    (fits : Meter.Fits s ((Meter.maxLiveUntil ctx).trace rates fuel))
    (ok : info.max_live_until_ledger_checked = .ok (some (encode bits))) :
    SorobanLean.SDK.Ledger.max_live_until_ledger (some ctx) = .ok (UInt32.ofBitVec bits) ∧
    SorobanLean.SDK.Storage.max_ttl (some ctx) =
      .ok (UInt32.ofNat (info.max_entry_ttl.val - 1)) := by
  have word := (import_success info ctx sequence ttl rates fuel s bits).mpr ⟨fits, ok⟩
  obtain ⟨v, h, read, bound⟩ := LedgerImport.sdk_success ctx rates fuel s _ word
  rw [Value.tryU32_fromU32] at h
  cases Option.some.inj h
  rw [ttl] at bound
  exact ⟨read, bound⟩

end Deadline
#assert_module_standard_axioms
#emit_soroban_theorem_type Deadline.max_checked
#emit_soroban_theorem_type Deadline.min_checked
#emit_soroban_theorem_type Deadline.max_getter
#emit_soroban_theorem_type Deadline.import_success
#emit_soroban_theorem_type Deadline.import_error
#emit_soroban_theorem_type Deadline.sdk_from_extraction
