import Augment
import NativeDispatchX2.Wire
import NativeLedgerContext.SharedBorrow
import SorobanLean.ProofAudit

namespace NativeDispatchX2

open Aeneas.Std
open SorobanLean Host Wasm
open NativeLedgerContext.SharedBorrow (Cell canBorrow held readVersion readWith)

/-- The checked EnvBase default is the same call in the ABI and dispatcher
    extracts. The source checker verifies this binding for the pinned Host. -/
structure Wire (Env : Type) where
  dispatchEnv : NativeDispatchU32.Code.soroban_env_common.env.Env Env Unit
  nativeEnv : NativeValAbi.Code.env.EnvBase Env Unit
  env : Env
  binding : ∀ bits : BitVec 32,
    dispatchEnv.EnvBaseInst.check_val_integrity env (NativeDispatchU32.Bridge.canonicalU32 bits) =
      NativeValAbi.Code.env.EnvBase.check_val_integrity.default nativeEnv env
        (NativeDispatchU32.Bridge.canonicalU32 bits)

def availableVersion (cell : Cell) : Option (BitVec 32) :=
  if NativeLedgerContext.SharedBorrow.canBorrow cell.counter then
    cell.ledger.map (fun snapshot => snapshot.protocolVersion.bv)
  else none

def pendingWord (cell : Cell) : Except Trap (BitVec 64) :=
  match availableVersion cell with
  | some version => .ok (Value.fromU32 version)
  | none => .error (.hostError 2 7)

private def forAugment : core.result.Result NativeLedgerContext.Code.soroban_env_common.num.U32Val
    NativeLedgerContext.Code.host.error.HostError →
    core.result.Result soroban_env_host.soroban_env_common.num.U32Val soroban_env_host.host.error.HostError
  | .Ok value => .Ok value
  | .Err error => .Err ⟨error.error, none⟩

private def augmentReceiver : soroban_env_host.host.Host := ()

/-- Execute the extracted getter and augmentation, then the canonical Wasmi
    return path or the observed diagnostics-disabled escalation. The wire
    extraction's unit error interface is unreachable for this getter. -/
def prepareResult {Env : Type} (wire : Wire Env) (host : NativeLedgerContext.Code.host.Host)
    (cell : Cell) : Result (Except Trap (BitVec 64)) := do
  let read ← NativeLedgerContext.Code.native_ledger_version_entry
    (NativeLedgerContext.SharedBorrow.projectHost cell host)
  let augmented ← NativeDispatchErrors.augmentThenEscalate augmentReceiver id (forAugment read)
  match augmented with
  | .error trap => .ok (.error trap)
  | .ok value =>
    let returned ← NativeDispatchU32.Code.vm.dispatch.proof_dispatch_u32_wire
      wire.dispatchEnv value wire.env ()
    match returned with
    | .Ok word => .ok (.ok word.bv)
    | .Err _ => .fail .undef

private theorem getter_result (host : NativeLedgerContext.Code.host.Host) (cell : Cell) :
    NativeLedgerContext.Code.native_ledger_version_entry
        (NativeLedgerContext.SharedBorrow.projectHost cell host) =
      .ok (match availableVersion cell with
        | some version => .Ok (NativeDispatchU32.Bridge.canonicalU32 version)
        | none => .Err NativeLedgerContext.Code.ledgerError) := by
  rw [NativeLedgerContext.SharedBorrow.version_import_matches_native]
  by_cases allowed : canBorrow cell.counter
  · cases payload : cell.ledger <;> simp [availableVersion, readVersion, readWith, held, allowed,
      payload, NativeDispatchU32.Bridge.canonicalU32]
  · simp [availableVersion, readVersion, readWith, allowed]

/-- The pending return or trap agrees with the shared-borrow ledger view for
    every counter state. On either path the ledger cell is restored. -/
theorem prepareResult_matches {Env : Type} (wire : Wire Env)
    (host : NativeLedgerContext.Code.host.Host) (cell : Cell) :
    prepareResult wire host cell = .ok (pendingWord cell) ∧
      (NativeLedgerContext.SharedBorrow.readVersion cell).after = cell := by
  refine ⟨?_, NativeLedgerContext.SharedBorrow.readWith_preserves_cell cell _⟩
  rw [prepareResult, getter_result, pendingWord]
  cases availableVersion cell with
  | none =>
    have escalated := NativeDispatchErrors.augment_then_escalate_preserves_type_code augmentReceiver id
      ⟨NativeLedgerContext.Code.ledgerError.error, none⟩ ⟨2, 7⟩ (by rfl) (by decide)
    simp [forAugment, escalated]
  | some bits =>
    have returned := NativeDispatchU32.Linked.x2_return_uses_native_integrity
      wire.dispatchEnv wire.nativeEnv wire.env () bits (wire.binding bits)
    let canonical := NativeDispatchU32.Bridge.canonicalU32 bits
    have augmented : NativeDispatchErrors.augmentThenEscalate augmentReceiver id (.Ok canonical) =
        .ok (.ok canonical) := by
      unfold NativeDispatchErrors.augmentThenEscalate
      rw [NativeDispatchErrors.augment_preserves_result, bind_ok]
    simp [forAugment, augmented, canonical, returned.1, returned.2]

end NativeDispatchX2

#audit_soroban_theorem NativeDispatchX2.prepareResult_matches
