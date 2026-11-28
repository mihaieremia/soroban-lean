import NativeDispatchX2.SharedHost

namespace NativeDispatchLedgerGetters

open Aeneas.Std
open SorobanLean Host Wasm
open NativeDispatchX2 (Wire)
open NativeDispatchX2.SharedHost (LedgerCell getterHost)
open NativeLedgerContext.Code (LedgerSnapshot ledgerError)
open NativeLedgerContext.SharedBorrow (canBorrow readWith)

inductive Getter where
  | sequence
  | maxLiveUntil

private def context (snapshot : LedgerSnapshot) : LedgerContext.Info :=
  ⟨snapshot.protocolVersion.bv, snapshot.sequence.bv, snapshot.timestamp.bv, Vector.replicate 32 0,
    snapshot.maxEntryTtl.bv⟩

private def readable (ledger : LedgerCell) : Option LedgerSnapshot :=
  if canBorrow ledger.counter then ledger.ledger else none

def get : Getter → Option LedgerContext.Info → Except LedgerContext.Error (BitVec 32)
  | .sequence => LedgerContext.getLedgerSequence
  | .maxLiveUntil => LedgerContext.getMaxLiveUntilLedger

def ledgerResult (getter : Getter) (ledger : LedgerCell) : Except LedgerContext.Error (BitVec 32) :=
  get getter ((readable ledger).map context)

def pending (getter : Getter) (ledger : LedgerCell) : Except Trap (BitVec 64) :=
  ((ledgerResult getter ledger).mapError GuestContext.errorTrap).map Value.fromU32

abbrev NativeReply := core.result.Result U64 NativeLedgerContext.Code.host.error.HostError

private def encode : Except LedgerContext.Error (BitVec 32) → NativeReply
  | .ok bits => .Ok ⟨Value.fromU32 bits⟩
  | .error _ => .Err ledgerError

def readGetter (getter : Getter) (ledger : LedgerCell) : NativeLedgerContext.SharedBorrow.Receipt U64 :=
  readWith ledger (fun snapshot => encode (get getter (some (context snapshot))))

def extractedGetter : Getter → NativeLedgerContext.Code.host.Host → Result NativeReply
  | .sequence => NativeLedgerContext.Code.native_ledger_sequence_entry
  | .maxLiveUntil => NativeLedgerContext.Code.native_max_live_until_ledger_entry

private theorem observed (ledger : LedgerCell) :
    (if (getterHost ledger).borrowBlocked then none else (getterHost ledger).ledger) = readable ledger := by
  by_cases allowed : canBorrow ledger.counter <;> simp [getterHost, readable, allowed]

private theorem native_result (getter : Getter) (ledger : LedgerCell) :
    extractedGetter getter (getterHost ledger) = .ok (encode (ledgerResult getter ledger)) := by
  let info := (readable ledger).map context
  cases getter with
  | sequence =>
    have aligned : NativeLedgerContext.Bridge.FieldsAgree (getterHost ledger) info := by
      change (if (getterHost ledger).borrowBlocked then none else (getterHost ledger).ledger).map
        (fun snapshot => (snapshot.protocolVersion.bv, snapshot.sequence.bv)) = _
      rw [observed, Option.map_map]
      rfl
    rw [extractedGetter, NativeLedgerContext.Bridge.ledger_sequence_matches _ info aligned]
    change _ = Result.ok (encode (LedgerContext.getLedgerSequence info))
    cases LedgerContext.getLedgerSequence info <;> rfl
  | maxLiveUntil =>
    have aligned : NativeLedgerContext.Bridge.DeadlineFieldsAgree (getterHost ledger) info := by
      change (if (getterHost ledger).borrowBlocked then none else (getterHost ledger).ledger).map
        (fun snapshot => (snapshot.sequence.bv, snapshot.maxEntryTtl.bv)) = _
      rw [observed, Option.map_map]
      rfl
    rw [extractedGetter, NativeLedgerContext.Bridge.max_live_until_matches _ info aligned]
    change _ = Result.ok (encode (LedgerContext.getMaxLiveUntilLedger info))
    cases LedgerContext.getMaxLiveUntilLedger info <;> rfl

theorem getter_matches_shared_read (getter : Getter) (ledger : LedgerCell) :
    extractedGetter getter (getterHost ledger) = .ok (readGetter getter ledger).result ∧
    (readGetter getter ledger).after = ledger := by
  refine ⟨?_, NativeLedgerContext.SharedBorrow.readWith_preserves_cell ledger _⟩
  rw [native_result]
  by_cases allowed : canBorrow ledger.counter
  · cases payload : ledger.ledger <;>
      cases getter <;> simp [ledgerResult, readable, readGetter, readWith, allowed, payload,
        NativeLedgerContext.SharedBorrow.held, get, LedgerContext.getLedgerSequence,
        LedgerContext.getMaxLiveUntilLedger, encode]
  · cases getter <;> simp [ledgerResult, readable, readGetter, readWith, allowed,
      get, LedgerContext.getLedgerSequence, LedgerContext.getMaxLiveUntilLedger, encode]

private def forAugment : NativeReply →
    core.result.Result soroban_env_host.soroban_env_common.num.U32Val soroban_env_host.host.error.HostError
  | .Ok value => .Ok value
  | .Err error => .Err ⟨error.error, none⟩

private def augmentReceiver : soroban_env_host.host.Host := ()

def prepareGetter {Env : Type} (wire : Wire Env) (getter : Getter) (ledger : LedgerCell) :
    Result (Except Trap (BitVec 64)) := do
  let read ← extractedGetter getter (getterHost ledger)
  let augmented ← NativeDispatchErrors.augmentThenEscalate augmentReceiver id (forAugment read)
  match augmented with
  | .error trap => .ok (.error trap)
  | .ok value =>
    let returned ← NativeDispatchU32.Code.vm.dispatch.proof_dispatch_u32_wire
      wire.dispatchEnv value wire.env ()
    match returned with
    | .Ok word => .ok (.ok word.bv)
    | .Err _ => .fail .undef

theorem prepareGetter_matches {Env : Type} (wire : Wire Env) (getter : Getter) (ledger : LedgerCell) :
    prepareGetter wire getter ledger = .ok (pending getter ledger) := by
  rw [prepareGetter, native_result, bind_ok, pending]
  cases result : ledgerResult getter ledger with
  | error error =>
    cases error
    have escalated := NativeDispatchErrors.augment_then_escalate_preserves_type_code augmentReceiver id
      ⟨ledgerError.error, none⟩ ⟨2, 7⟩ (by rfl) (by decide)
    simp [encode, forAugment, escalated, Except.map, Except.mapError, GuestContext.errorTrap]
  | ok bits =>
    have returned := NativeDispatchU32.Linked.x2_return_uses_native_integrity
      wire.dispatchEnv wire.nativeEnv wire.env () bits (wire.binding bits)
    let canonical := NativeDispatchU32.Bridge.canonicalU32 bits
    have augmented : NativeDispatchErrors.augmentThenEscalate augmentReceiver id (.Ok canonical) = .ok (.ok canonical) := by
      unfold NativeDispatchErrors.augmentThenEscalate
      rw [NativeDispatchErrors.augment_preserves_result, bind_ok]
    change Aeneas.Std.bind (NativeDispatchErrors.augmentThenEscalate augmentReceiver id (.Ok canonical)) _ =
      Result.ok (Except.ok (Value.fromU32 bits))
    rw [augmented, bind_ok]
    change Aeneas.Std.bind (NativeDispatchU32.Code.vm.dispatch.proof_dispatch_u32_wire
      wire.dispatchEnv canonical wire.env ()) _ = _
    rw [returned.1, bind_ok]
    exact congrArg (fun bits => Result.ok (Except.ok bits)) returned.2

theorem unavailable_traps {Env : Type} (wire : Wire Env) (getter : Getter) (ledger : LedgerCell)
    (unavailable : ¬ canBorrow ledger.counter ∨ ledger.ledger = none) :
    prepareGetter wire getter ledger = .ok (.error (.hostError 2 7)) := by
  have absent : readable ledger = none := by
    rcases unavailable with blocked | empty
    · simp [readable, blocked]
    · simp [readable, empty]
  rw [prepareGetter_matches]
  cases getter <;> simp [pending, ledgerResult, absent, get, LedgerContext.getLedgerSequence,
    LedgerContext.getMaxLiveUntilLedger, Except.map, Except.mapError, GuestContext.errorTrap]

theorem max_live_until_overflow_traps {Env : Type} (wire : Wire Env) (ledger : LedgerCell)
    (snapshot : LedgerSnapshot) (allowed : canBorrow ledger.counter) (present : ledger.ledger = some snapshot)
    (overflow : 2^32 ≤ snapshot.sequence.bv.toNat + (snapshot.maxEntryTtl.bv.toNat - 1)) :
    prepareGetter wire .maxLiveUntil ledger = .ok (.error (.hostError 2 7)) := by
  have none := (LedgerContext.checked_live_until_ledger_none_iff snapshot.sequence.bv snapshot.maxEntryTtl.bv).mpr overflow
  rw [prepareGetter_matches]
  simp [pending, ledgerResult, readable, allowed, present, get, LedgerContext.getMaxLiveUntilLedger,
    context, none, Except.map, Except.mapError, GuestContext.errorTrap]

/-- Carry the read-only U32 outcome into the already proved x/2 metering path.
    The witness is used only to transport that theorem. -/
def meterWitness (getter : Getter) (ledger : LedgerCell) : LedgerCell :=
  { ledger with ledger := match ledgerResult getter ledger with
    | .ok bits => ledger.ledger.map fun snapshot => { snapshot with protocolVersion := (⟨bits⟩ : U32) }
    | .error _ => none }

theorem witness_result (getter : Getter) (ledger : LedgerCell) :
    NativeDispatchX2.ledgerResult (meterWitness getter ledger) = ledgerResult getter ledger := by
  cases result : ledgerResult getter ledger with
  | error error =>
    cases error
    simp [meterWitness, result, NativeDispatchX2.ledgerResult, NativeDispatchX2.availableVersion]
  | ok bits =>
    have present : readable ledger ≠ none := by
      intro empty
      cases getter <;> simp [ledgerResult, empty, get, LedgerContext.getLedgerSequence,
        LedgerContext.getMaxLiveUntilLedger] at result
    have allowed : canBorrow ledger.counter := by
      by_contra denied
      exact present (by simp [readable, denied])
    cases payload : ledger.ledger with
    | none => exact False.elim (present (by simp [readable, allowed, payload]))
    | some snapshot =>
      simp only [meterWitness, result, NativeDispatchX2.ledgerResult, NativeDispatchX2.availableVersion,
        payload, Option.map_some, ite_eq_left allowed]

end NativeDispatchLedgerGetters

#audit_soroban_theorem NativeDispatchLedgerGetters.getter_matches_shared_read
#audit_soroban_theorem NativeDispatchLedgerGetters.prepareGetter_matches
#audit_soroban_theorem NativeDispatchLedgerGetters.unavailable_traps
#audit_soroban_theorem NativeDispatchLedgerGetters.max_live_until_overflow_traps
