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

private def observedLedger (host : Code.host.Host) : Option LedgerSnapshot :=
  if host.borrowBlocked then none else host.ledger

theorem with_ledger_info_spec {F T : Type}
    (callback : core.ops.function.FnOnce F ledger_info.LedgerInfo
      (core.result.Result T Code.host.error.HostError)) (host : Code.host.Host) (f : F) :
    Code.host.Host.with_ledger_info callback host f =
      match observedLedger host with
      | some ledger => callback.call_once f ledger.toNative
      | none => .ok (.Err ledgerError) := by
  obtain ⟨ledger, blocked⟩ := host
  cases blocked <;> cases ledger <;> simp
    [Code.host.Host.with_ledger_info, Code.host.Host.try_borrow_ledger, observedLedger,
      core.result.Result.Insts.CoreOpsTry.branch, core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
      core.option.Option.as_ref, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      bind_ok, Array.to_slice, lift, Code.host.error.Host.err, ledgerError]
  exact ⟨rfl, rfl⟩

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

private def guestReply (memory : Option MemoryState) (table : GuestObjects.Table) :
    core.result.Result U64 Code.host.error.HostError → VM.HostReply GuestObjects.Table
  | .Ok wire => { result := .ok (some (.i64 wire.bv)), memory, state := table }
  | .Err err => {
      result := .error (.hostError (UInt32.ofNat err.error.1.bv.toNat)
        (UInt32.ofNat err.error.2.bv.toNat)), memory, state := table }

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

end NativeLedgerContext.Bridge
