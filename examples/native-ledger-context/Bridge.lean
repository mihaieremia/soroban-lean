import NativeLedgerContext.Code.Funs
import SorobanLean.Host.GuestContext

namespace NativeLedgerContext.Bridge

open Aeneas Aeneas.Std
open SorobanLean.Host
open SorobanLean.Wasm
open Code

private theorem shift_left_tag (word : U64) :
    word <<< 8#usize = .ok (⟨(show BitVec 64 from word.bv) <<< 8⟩ : U64) := rfl

private theorem shift_left_minor (word : U64) :
    word <<< 24#usize = .ok (⟨(show BitVec 64 from word.bv) <<< 24⟩ : U64) := rfl

theorem encode_u32 (value : U32) :
    Code.soroban_env_common.num.U32Val.Insts.CoreConvertFromU32.from value =
      .ok ⟨SorobanLean.Host.Value.fromU32 value.bv⟩ := by
  simp only [Code.soroban_env_common.num.U32Val.Insts.CoreConvertFromU32.from,
    core.convert.IntoFrom.into,
    Code.soroban_env_common.val.Val.Insts.CoreConvertFromU32.from,
    Code.soroban_env_common.val.Val.Insts.CoreConvertFromU32Val.from,
    Code.soroban_env_common.num.Val.from_u32,
    Code.soroban_env_common.val.Val.from_major_minor_and_tag,
    Code.soroban_env_common.val.Val.from_body_and_tag, Code.soroban_env_common.val.MINOR_BITS,
    Code.soroban_env_common.val.TAG_BITS, shift_left_tag, shift_left_minor, bind_ok, lift]
  change Result.ok (⟨((((show BitVec 32 from value.bv).setWidth 64 <<< 24) ||| 0) <<< 8)
    ||| (4 : BitVec 64)⟩ : U64) = _
  apply congrArg (fun bits => Result.ok (⟨bits⟩ : U64))
  simp [SorobanLean.Host.Value.fromU32, SorobanLean.Host.Value.packFields_shift_or,
    SorobanLean.Host.Value.Tag.u32Val, ← BitVec.shiftLeft_add]

theorem encode_internal_error :
    Code.soroban_env_common.error.Error.from_type_and_code .Context .InternalError =
      .ok ledgerError.error := by
  simp only [Code.soroban_env_common.error.Error.from_type_and_code,
    Code.soroban_env_common.error.Error.from_major_minor,
    Code.soroban_env_common.val.Val.from_major_minor_and_tag,
    Code.soroban_env_common.val.Val.from_body_and_tag, Code.soroban_env_common.val.MINOR_BITS,
    Code.soroban_env_common.val.TAG_BITS, shift_left_tag, shift_left_minor, bind_ok, lift]
  rfl

private theorem shift_right_tag (word : U64) :
    word >>> 8#usize = .ok (⟨(show BitVec 64 from word.bv) >>> 8⟩ : U64) := rfl

theorem small_u64_threshold (word : U64) :
    Code.soroban_env_common.num.is_small_u64 word =
      .ok (decide (word.bv.toNat < GuestU64.smallMaxExclusive)) := by
  simp only [Code.soroban_env_common.num.is_small_u64, Code.soroban_env_common.val.TAG_BITS,
    shift_left_tag, shift_right_tag, bind_ok]
  apply congrArg Result.ok
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  let bits : BitVec 64 := word.bv
  let recovered : BitVec 64 := bits <<< (8 : Nat) >>> (8 : Nat)
  change word = (⟨recovered⟩ : U64) ↔ bits < (0x100000000000000 : BitVec 64)
  have equal : word = (⟨recovered⟩ : U64) ↔ bits = recovered := by
    constructor
    · intro same
      exact congrArg UScalar.bv same
    · intro same
      apply UScalar.eq_of_val_eq
      exact congrArg BitVec.toNat same
  rw [equal]
  have recoveredNat : recovered.toNat = bits.toNat % 2^56 := by
    simp only [recovered, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    change ((bits.toNat * 256) % ((2^56) * 256)) / 256 = _
    rw [Nat.mul_mod_mul_right]
    omega
  change bits = recovered ↔ bits.toNat < 2^56
  rw [← BitVec.toNat_inj, recoveredNat]
  constructor
  · intro unchanged
    have bound := Nat.mod_lt bits.toNat (show 0 < 2^56 by decide)
    omega
  · intro fits
    exact (Nat.mod_eq_of_lt fits).symm

theorem encode_inline_u64 (word : U64) :
    Code.soroban_env_common.val.Val.from_body_and_tag word .U64Small =
      .ok ⟨GuestU64.encodeInline word.bv⟩ := by
  simp only [Code.soroban_env_common.val.Val.from_body_and_tag, Code.soroban_env_common.val.TAG_BITS,
    shift_left_tag, bind_ok, lift]
  change Result.ok (⟨(show BitVec 64 from word.bv) <<< (8 : Nat) ||| (6 : BitVec 64)⟩ : U64) = _
  apply congrArg (fun bits => Result.ok (⟨bits⟩ : U64))
  apply BitVec.eq_of_toNat_eq
  simp only [GuestU64.encodeInline, SorobanLean.Host.Value.pack_nat, BitVec.toNat_setWidth,
    BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  change ((word.bv.toNat * 256) % ((2^56) * 256)) ||| 6 = (word.bv.toNat % 2^56) * 256 + 6
  rw [Nat.mul_mod_mul_right, Nat.mul_comm (word.bv.toNat % 2^56)]
  exact (Nat.two_pow_add_eq_or_of_lt (show 6 < 2^8 by decide) _).symm

private theorem try_from_u64_small (word : U64) :
    Code.soroban_env_common.num.U64Small.Insts.CoreConvertTryFromU64ConversionError.try_from word = .ok
      (if word.bv.toNat < GuestU64.smallMaxExclusive then .Ok ⟨GuestU64.encodeInline word.bv⟩
       else .Err ()) := by
  simp [Code.soroban_env_common.num.U64Small.Insts.CoreConvertTryFromU64ConversionError.try_from,
    small_u64_threshold, encode_inline_u64, bind_ok]
  split <;> rfl

theorem max_live_until_checked (ledger : ledger_info.LedgerInfo) :
    ledger_info.LedgerInfo.max_live_until_ledger_checked ledger = .ok
      ((LedgerContext.checkedLiveUntilLedger ledger.sequence_number.bv ledger.max_entry_ttl.bv).map
        fun bits => (⟨bits⟩ : U32)) := by
  let ttl := ledger.max_entry_ttl
  let sequence := ledger.sequence_number
  let offset := core.num.U32.saturating_sub ttl 1#u32
  have offsetVal : offset.val = ttl.val - 1 := by
    have bound : ttl.val - 1 < 2^32 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) ttl.bv.isLt
    change (BitVec.ofNat 32 (max 0 (ttl.val - 1))).toNat = ttl.val - 1
    simp only [Nat.zero_le, max_eq_right, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  change Aeneas.Std.bind (.ok offset) (fun value => .ok (U32.checked_add sequence value)) =
    .ok ((LedgerContext.checkedLiveUntilLedger sequence.bv ttl.bv).map fun bits => (⟨bits⟩ : U32))
  rw [bind_ok]
  have checked := U32.checked_add_bv_spec sequence offset
  cases sum : U32.checked_add sequence offset with
  | none =>
    rw [sum, offsetVal, U32.max_eq] at checked
    have overflow : 2^32 ≤ sequence.bv.toNat + (ttl.bv.toNat - 1) := by
      change 2^32 ≤ sequence.val + (ttl.val - 1)
      omega
    simp only [LedgerContext.checkedLiveUntilLedger, ite_eq_right (Nat.not_lt.mpr overflow), Option.map_none]
  | some result =>
    rw [sum] at checked
    obtain ⟨bound, exactSum, _⟩ := checked
    rw [offsetVal, U32.max_eq] at bound
    have fits : sequence.bv.toNat + (ttl.bv.toNat - 1) < 2^32 := by
      change sequence.val + (ttl.val - 1) < 2^32
      omega
    have exactBits : result.bv = BitVec.ofNat 32 (sequence.bv.toNat + (ttl.bv.toNat - 1)) := by
      change result.bv = BitVec.ofNat 32 (sequence.val + (ttl.val - 1))
      rw [← U32.BitVec_ofNat_val result, exactSum, offsetVal]
    simp only [LedgerContext.checkedLiveUntilLedger, ite_eq_left fits, Option.map_some]
    cases result
    cases exactBits
    rfl

private def observedLedger (host : Code.host.Host) : Option LedgerSnapshot :=
  if host.borrowBlocked then none else host.ledger

theorem with_ledger_info_spec {F T : Type}
    (callback : core.ops.function.FnOnce F ledger_info.LedgerInfo
      (core.result.Result T Code.host.error.HostError)) (host : Code.host.Host) (f : F) :
    Code.host.Host.with_ledger_info callback host f =
      match observedLedger host with
      | some ledger => callback.call_once f ledger.toNative
      | none => .ok (.Err ledgerError) := by
  obtain ⟨ledger, blocked, allocation, copyCharge, bytesAllocation⟩ := host
  cases blocked <;> cases ledger <;> simp
    [Code.host.Host.with_ledger_info, Code.host.Host.try_borrow_ledger, observedLedger,
      core.result.Result.Insts.CoreOpsTry.branch, core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
      core.option.Option.as_ref, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      bind_ok, Array.to_slice, lift, Code.host.error.Host.err, ledgerError]
  rfl

/-- Align the fields read by these getters. A blocked native borrow and missing
    ledger metadata both yield Context/InternalError. -/
def FieldsAgree (host : Code.host.Host) (info : Option LedgerContext.Info) : Prop :=
  (observedLedger host).map (fun ledger => (ledger.protocolVersion.bv, ledger.sequence.bv)) =
    info.map (fun ledger => (ledger.protocolVersion, ledger.sequence))

private def nativeResult (result : Except LedgerContext.Error (BitVec 32)) :
    core.result.Result U64 Code.host.error.HostError :=
  match result with
  | .ok bits => .Ok ⟨SorobanLean.Host.Value.fromU32 bits⟩
  | .error _ => .Err ledgerError

theorem ledger_version_matches (host : Code.host.Host) (info : Option LedgerContext.Info)
    (aligned : FieldsAgree host info) :
    native_ledger_version_entry host = .ok (nativeResult (LedgerContext.getLedgerVersion info)) := by
  unfold FieldsAgree at aligned
  unfold native_ledger_version_entry Code.host.Host.native_get_ledger_version
    Code.host.Host.get_ledger_protocol_version
  rw [with_ledger_info_spec]
  cases read : observedLedger host <;> cases info <;> simp_all
    [LedgerContext.getLedgerVersion, nativeResult, LedgerSnapshot.toNative, encode_u32,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      Code.host.Host.get_ledger_protocol_version.closure.Insts.CoreOpsFunctionFnOnceTupleShared0LedgerInfoResultU32HostError.call_once,
      core.convert.IntoFrom.into, bind_ok]

theorem ledger_sequence_matches (host : Code.host.Host) (info : Option LedgerContext.Info)
    (aligned : FieldsAgree host info) :
    native_ledger_sequence_entry host = .ok (nativeResult (LedgerContext.getLedgerSequence info)) := by
  unfold FieldsAgree at aligned
  unfold native_ledger_sequence_entry Code.host.Host.native_get_ledger_sequence
  rw [with_ledger_info_spec]
  cases read : observedLedger host <;> cases info <;> simp_all
    [LedgerContext.getLedgerSequence, nativeResult, LedgerSnapshot.toNative, encode_u32,
      Code.host.Host.native_get_ledger_sequence.closure.Insts.CoreOpsFunctionFnOnceTupleShared0LedgerInfoResultU32ValHostError.call_once,
      core.convert.IntoFrom.into, bind_ok]

def DeadlineFieldsAgree (host : Code.host.Host) (info : Option LedgerContext.Info) : Prop :=
  (observedLedger host).map (fun ledger => (ledger.sequence.bv, ledger.maxEntryTtl.bv)) =
    info.map (fun ledger => (ledger.sequence, ledger.maxEntryTtl))

theorem max_live_until_matches (host : Code.host.Host) (info : Option LedgerContext.Info)
    (aligned : DeadlineFieldsAgree host info) :
    native_max_live_until_ledger_entry host = .ok (nativeResult (LedgerContext.getMaxLiveUntilLedger info)) := by
  unfold DeadlineFieldsAgree at aligned
  unfold native_max_live_until_ledger_entry Code.host.Host.native_get_max_live_until_ledger
    Code.host.ledger_info_helper.Host.max_live_until_ledger
  rw [with_ledger_info_spec]
  cases read : observedLedger host <;> cases info <;> simp_all [LedgerContext.getMaxLiveUntilLedger,
    nativeResult, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok]
  rename_i snapshot context
  cases computed : LedgerContext.checkedLiveUntilLedger context.sequence context.maxEntryTtl <;>
    simp_all [LedgerSnapshot.toNative, max_live_until_checked, encode_u32, encode_internal_error,
      Code.host.ledger_info_helper.Host.max_live_until_ledger.closure.Insts.CoreOpsFunctionFnOnceTupleShared0LedgerInfoResultU32HostError.call_once,
      Code.host.ledger_info_helper.Host.max_live_until_ledger.closure.closure.Insts.CoreOpsFunctionFnOnceTupleHostError.call_once,
      core.option.Option.ok_or_else, Code.host.error.HostError.Insts.CoreConvertFrom.from,
      core.convert.IntoFrom.into, bind_ok]
  rfl

private def guestReply (memory : Option MemoryState) (table : GuestObjects.Table) :
    core.result.Result U64 Code.host.error.HostError → VM.HostReply GuestObjects.Table
  | .Ok wire => { result := .ok (some (.i64 wire.bv)), memory, state := table }
  | .Err err => {
      result := .error (.hostError (UInt32.ofNat (SorobanLean.Host.Value.minor err.error.bv).toNat)
        (UInt32.ofNat (SorobanLean.Host.Value.major err.error.bv).toNat)), memory, state := table }

def TimestampFieldAgrees (self : Code.host.Host) (info : Option LedgerContext.Info) : Prop :=
  (observedLedger self).map (fun ledger => ledger.timestamp.bv) = info.map (·.timestamp)

private def nativeTimestampResult (self : Code.host.Host) :
    Except LedgerContext.Error (BitVec 64) → core.result.Result U64 Code.host.error.HostError
  | .error _ => .Err ledgerError
  | .ok bits => if bits.toNat < GuestU64.smallMaxExclusive then
      .Ok ⟨GuestU64.encodeInline bits⟩
    else self.allocateU64 ⟨bits⟩

/-- Wide values call the supplied allocator with the full timestamp. This also
    accounts for the encoded error when allocation fails. -/
theorem ledger_timestamp_matches (self : Code.host.Host) (info : Option LedgerContext.Info)
    (aligned : TimestampFieldAgrees self info) :
    native_ledger_timestamp_entry self = .ok (nativeTimestampResult self (LedgerContext.getLedgerTimestamp info)) := by
  unfold TimestampFieldAgrees at aligned
  unfold native_ledger_timestamp_entry Code.host.timestamp_extraction.Host.native_get_ledger_timestamp
  rw [with_ledger_info_spec]
  cases read : observedLedger self <;> cases info <;> simp_all [LedgerContext.getLedgerTimestamp, nativeTimestampResult]
  rename_i snapshot context
  have timestamp : snapshot.timestamp = (⟨context.timestamp⟩ : U64) := by
    apply UScalar.eq_of_val_eq
    exact congrArg BitVec.toNat aligned
  simp only [LedgerSnapshot.toNative, timestamp, try_from_u64_small,
    Code.host.timestamp_extraction.Host.native_get_ledger_timestamp.closure.Insts.CoreOpsFunctionFnOnceTupleShared1LedgerInfoResultU64ValHostError.call_once,
    Code.soroban_env_common.num.U64Val.Insts.Soroban_env_hostHostTimestamp_extractionTimestampTryFromVal.try_from_val,
    bind_ok]
  by_cases small : context.timestamp.toNat < GuestU64.smallMaxExclusive <;>
    cases allocation : self.allocateU64Index ⟨context.timestamp⟩ <;>
    simp [small, allocation,
      Code.host.Host.Insts.Soroban_env_hostHostTimestamp_extractionObjectAllocation.obj_from_u64,
      Code.soroban_env_common.num.U64Val.Insts.CoreConvertFromU64Small.from,
      Code.soroban_env_common.num.U64Val.Insts.CoreConvertFromU64Object.from,
      Code.host.Host.allocateU64, Code.host.error.HostError.Insts.CoreConvertFrom.from,
      Code.host.error.HostError.Insts.CoreConvertIntoError.into,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.IntoFrom.into, bind_ok]

theorem timestamp_unavailable_guest_import (self : Code.host.Host)
    (aligned : TimestampFieldAgrees self none) (contractId : Option (BitVec 256))
    (memory : Option MemoryState) (table : GuestObjects.Table) :
    native_ledger_timestamp_entry self = .ok (.Err ledgerError) ∧
      GuestContext.invoke none contractId ⟨"x", "4", 0⟩ #[] memory table =
        guestReply memory table (.Err ledgerError) := by
  exact ⟨ledger_timestamp_matches self none aligned, rfl⟩

theorem timestamp_inline_guest_import (self : Code.host.Host) (info : LedgerContext.Info)
    (aligned : TimestampFieldAgrees self (some info))
    (small : info.timestamp.toNat < GuestU64.smallMaxExclusive) (contractId : Option (BitVec 256))
    (memory : Option MemoryState) (table : GuestObjects.Table) :
    native_ledger_timestamp_entry self = .ok (.Ok ⟨GuestU64.encodeInline info.timestamp⟩) ∧
      GuestContext.invoke (some info) contractId ⟨"x", "4", 0⟩ #[] memory table =
        guestReply memory table (.Ok ⟨GuestU64.encodeInline info.timestamp⟩) := by
  constructor
  · simp [ledger_timestamp_matches self (some info) aligned, LedgerContext.getLedgerTimestamp,
      nativeTimestampResult, small]
  · simp [GuestContext.ledger_timestamp_wire, LedgerContext.getLedgerTimestamp, Except.mapError,
      Except.bind, GuestObjects.encode, small, guestReply]

private theorem absolute_object_index (index : Nat) (tag : BitVec 8) (fits : index < 2^31) :
    (SorobanLean.Host.Value.major (absoluteObjectReference index tag).bv).toNat = 2 * index + 1 := by
  change (SorobanLean.Host.Value.major
    (SorobanLean.Host.Value.packFields (BitVec.ofNat 32 (2 * index + 1)) 0 tag)).toNat = _
  rw [SorobanLean.Host.Value.major_packFields, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- Under a successful native allocation and guest-relative table capacity,
    the returned native absolute handle corresponds to a new guest handle
    whose object contains the full timestamp. -/
theorem timestamp_wide_guest_import (self : Code.host.Host) (info : LedgerContext.Info)
    (aligned : TimestampFieldAgrees self (some info))
    (wide : GuestU64.smallMaxExclusive ≤ info.timestamp.toNat) (absoluteIndex : Nat)
    (allocated : self.allocateU64Index ⟨info.timestamp⟩ = .ok absoluteIndex)
    (absoluteCapacity : absoluteIndex < 2^31)
    (contractId : Option (BitVec 256)) (memory : Option MemoryState) (table : GuestObjects.Table)
    (capacity : table.size < 2^31) :
    let object := GuestObjects.Object.scalar (.u64 info.timestamp)
    let relative := GuestObjects.reference table.size object.tag
    native_ledger_timestamp_entry self = .ok (.Ok (absoluteU64Reference absoluteIndex)) ∧
      (SorobanLean.Host.Value.major (absoluteU64Reference absoluteIndex).bv).toNat = 2 * absoluteIndex + 1 ∧
      GuestContext.invoke (some info) contractId ⟨"x", "4", 0⟩ #[] memory table =
        { result := .ok (some (.i64 relative)), memory, state := table.push object } ∧
      GuestObjects.lookup (table.push object) relative = .ok object := by
  dsimp only
  have notSmall := Nat.not_lt.mpr wide
  refine ⟨?_, absolute_object_index absoluteIndex 64 absoluteCapacity, ?_,
    GuestObjects.alloc_lookup table _ capacity⟩
  · simp [ledger_timestamp_matches self (some info) aligned, LedgerContext.getLedgerTimestamp,
      nativeTimestampResult, notSmall, Code.host.Host.allocateU64, allocated]
  · simp only [Nat.reducePow] at capacity
    simp [GuestContext.ledger_timestamp_wire, LedgerContext.getLedgerTimestamp, Except.mapError,
      Except.bind, GuestObjects.encode, notSmall, GuestObjects.alloc, capacity]

theorem version_guest_import (host : Code.host.Host) (info : Option LedgerContext.Info)
    (aligned : FieldsAgree host info) (contractId : Option (BitVec 256))
    (memory : Option MemoryState) (table : GuestObjects.Table) :
    ∃ result, native_ledger_version_entry host = .ok result ∧
      GuestContext.invoke info contractId ⟨"x", "2", 0⟩ #[] memory table =
        guestReply memory table result := by
  refine ⟨_, ledger_version_matches host info aligned, ?_⟩
  rw [GuestContext.ledger_version_wire]
  cases info <;> rfl

theorem sequence_guest_import (host : Code.host.Host) (info : Option LedgerContext.Info)
    (aligned : FieldsAgree host info) (contractId : Option (BitVec 256))
    (memory : Option MemoryState) (table : GuestObjects.Table) :
    ∃ result, native_ledger_sequence_entry host = .ok result ∧
      GuestContext.invoke info contractId ⟨"x", "3", 0⟩ #[] memory table =
        guestReply memory table result := by
  refine ⟨_, ledger_sequence_matches host info aligned, ?_⟩
  rw [GuestContext.ledger_sequence_wire]
  cases info <;> rfl

theorem max_live_until_guest_import (host : Code.host.Host) (info : Option LedgerContext.Info)
    (aligned : DeadlineFieldsAgree host info) (contractId : Option (BitVec 256))
    (memory : Option MemoryState) (table : GuestObjects.Table) :
    ∃ result, native_max_live_until_ledger_entry host = .ok result ∧
      GuestContext.invoke info contractId ⟨"x", "8", 0⟩ #[] memory table =
        guestReply memory table result := by
  refine ⟨_, max_live_until_matches host info aligned, ?_⟩
  rw [GuestContext.max_live_until_ledger_wire]
  cases LedgerContext.getMaxLiveUntilLedger info with
  | ok _ => rfl
  | error error => cases error; rfl

private theorem clone_byte_slice (bytes : Slice U8) :
    alloc.slice.Slice.to_vec core.clone.CloneU8 bytes = .ok ⟨bytes⟩ := by
  have spec := alloc.slice.Slice.to_vec_spec core.clone.CloneU8 bytes (fun _ _ => rfl)
  generalize alloc.slice.Slice.to_vec core.clone.CloneU8 bytes = result at spec ⊢
  cases result using Result.cases with
  | ret copied =>
    have same := (Aeneas.Std.WP.spec_ok copied).mp spec
    cases copied
    cases same
    rfl
  | vis effect continuation => exact False.elim ((Aeneas.Std.WP.spec_vis effect continuation).mp spec)
  | div => exact False.elim (Aeneas.Std.WP.spec_div.mp spec)

private theorem scbytes_from_vec32 (self : Code.host.Host) (bytes : alloc.vec.Vec U8)
    (length : bytes.slice.val.length = 32) :
    Code.host.conversion.Host.scbytes_from_vec self bytes = .ok (.Ok bytes) := by
  have lengthWord : alloc.vec.Vec.len bytes = 32#usize := by
    apply UScalar.eq_of_val_eq
    exact length
  have castWord : UScalar.cast .U32 (32#usize) = 32#u32 := by
    apply UScalar.eq_of_val_eq
    simp [UScalar.cast_val_eq]
  simp [Code.host.conversion.Host.scbytes_from_vec,
    Code.stellar_xdr.generated.BytesM.Insts.CoreConvertTryFromVecU8Error.try_from,
    lengthWord, core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from,
    core.num.tryFromUScalar, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    U32.max_eq, castWord, bind_ok]

private theorem as_slice_len32 (networkId : Std.Array U8 32#usize) :
    Slice.len (Std.Array.to_slice networkId) = 32#usize := by
  apply UScalar.eq_of_val_eq
  simp [Std.Array.to_slice]

private theorem scbytes_from_network_id (self : Code.host.Host) (networkId : Std.Array U8 32#usize) :
    Code.host.conversion.Host.scbytes_from_slice self (Std.Array.to_slice networkId) = .ok
      (match self.chargeBytesCopy 32#u64 with
       | .ok () => .Ok ⟨Std.Array.to_slice networkId⟩
       | .error error => .Err ⟨error, none⟩) := by
  have cast : UScalar.cast .U64 (32#usize) = 32#u64 := by
    apply UScalar.eq_of_val_eq
    simp [UScalar.cast_val_eq]
  have wrap := scbytes_from_vec32 self ⟨Std.Array.to_slice networkId⟩ (by
    simp [Std.Array.to_slice])
  cases charged : self.chargeBytesCopy 32#u64 with
  | error error =>
    simp [Code.host.conversion.Host.scbytes_from_slice, Code.host.conversion.Host.metered_slice_to_vec,
      Code.host.conversion.Host.native_charge_ledger_bytes_copy, as_slice_len32, cast, charged,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok, lift]
  | ok success =>
    cases success
    simp [Code.host.conversion.Host.scbytes_from_slice, Code.host.conversion.Host.metered_slice_to_vec,
      Code.host.conversion.Host.native_charge_ledger_bytes_copy, as_slice_len32, cast, charged,
      core.result.Result.Insts.CoreOpsTry.branch, clone_byte_slice,
      wrap, bind_ok, lift]

private def nativeNetworkIdResult (self : Code.host.Host) :
    core.result.Result U64 Code.host.error.HostError :=
  match observedLedger self with
  | none => .Err ledgerError
  | some ledger =>
    match self.chargeBytesCopy 32#u64 with
    | .error error => .Err ⟨error, none⟩
    | .ok () => self.allocateBytes ledger.networkId.val

/-- The getter charges a 32-byte copy and allocates the copied sequence in its
    original order. Failure of either operation is returned as a host error. -/
theorem ledger_network_id_matches (self : Code.host.Host) :
    native_ledger_network_id_entry self = .ok (nativeNetworkIdResult self) := by
  unfold native_ledger_network_id_entry Code.host.Host.native_get_ledger_network_id
  rw [with_ledger_info_spec]
  cases available : observedLedger self with
  | none => simp [nativeNetworkIdResult, available]
  | some ledger =>
    simp only [nativeNetworkIdResult, available, LedgerSnapshot.toNative,
      Code.host.Host.native_get_ledger_network_id.closure.Insts.CoreOpsFunctionFnOnceTupleShared1LedgerInfoResultBytesObjectHostError.call_once,
      scbytes_from_network_id, lift, bind_ok]
    cases self.chargeBytesCopy 32#u64 with
    | error error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok]
    | ok success =>
      cases success
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        Code.host.Host.native_allocate_ledger_bytes, bind_ok, Std.Array.to_slice]

def networkIdBytes (snapshot : LedgerSnapshot) : ByteArray :=
  ⟨(snapshot.networkId.val.map fun byte => UInt8.ofNat byte.val).toArray⟩

theorem network_id_bytes_size (snapshot : LedgerSnapshot) : (networkIdBytes snapshot).size = 32 := by
  simp [networkIdBytes, ByteArray.size, snapshot.networkId.property]

theorem network_id_unavailable_guest_import (self : Code.host.Host)
    (unavailable : self.borrowBlocked = true ∨ self.ledger = none) (contractId : Option (BitVec 256))
    (memory : Option MemoryState) (table : GuestObjects.Table) :
    native_ledger_network_id_entry self = .ok (.Err ledgerError) ∧
      GuestContext.invoke none contractId ⟨"x", "6", 0⟩ #[] memory table =
        guestReply memory table (.Err ledgerError) := by
  refine ⟨?_, rfl⟩
  rw [ledger_network_id_matches]
  rcases unavailable with blocked | absent
  · simp [nativeNetworkIdResult, observedLedger, blocked]
  · simp [nativeNetworkIdResult, observedLedger, absent]

theorem network_id_guest_import (self : Code.host.Host) (snapshot : LedgerSnapshot)
    (present : self.ledger = some snapshot) (borrowed : self.borrowBlocked = false)
    (info : LedgerContext.Info) (aligned : networkIdBytes snapshot = ⟨info.networkId.toArray⟩)
    (copied : self.chargeBytesCopy 32#u64 = .ok ()) (absoluteIndex : Nat)
    (allocated : self.allocateBytesIndex snapshot.networkId.val = .ok absoluteIndex)
    (absoluteCapacity : absoluteIndex < 2^31)
    (contractId : Option (BitVec 256)) (memory : Option MemoryState) (table : GuestObjects.Table)
    (capacity : table.size < 2^31) :
    let object := GuestObjects.Object.bytes (networkIdBytes snapshot)
    let relative := GuestObjects.reference table.size object.tag
    native_ledger_network_id_entry self = .ok (.Ok (absoluteBytesReference absoluteIndex)) ∧
      (SorobanLean.Host.Value.major (absoluteBytesReference absoluteIndex).bv).toNat = 2 * absoluteIndex + 1 ∧
      GuestContext.invoke (some info) contractId ⟨"x", "6", 0⟩ #[] memory table =
        { result := .ok (some (.i64 relative)), memory, state := table.push object } ∧
      GuestObjects.lookup (table.push object) relative = .ok object := by
  dsimp only
  refine ⟨?_, absolute_object_index absoluteIndex 72 absoluteCapacity, ?_,
    GuestObjects.alloc_lookup table _ capacity⟩
  · simp [ledger_network_id_matches, nativeNetworkIdResult, observedLedger, present, borrowed,
      copied, Code.host.Host.allocateBytes, allocated]
  · simp only [Nat.reducePow] at capacity
    simp [GuestContext.ledger_network_id_wire, LedgerContext.getLedgerNetworkId, Except.mapError,
      Except.bind, GuestObjects.alloc, capacity, aligned]

end NativeLedgerContext.Bridge
