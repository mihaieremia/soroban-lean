import NativeLedgerContext.Bridge
import SorobanLean.Host.ImportDispatch
import SorobanLean.ProofAudit

namespace NativeLedgerMetered

open Aeneas.Std
open NativeLedgerContext NativeLedgerContext.Code
open NativeLedgerContext.Bridge
open SorobanLean Host Wasm

private def wordOfReply : Except Trap (Option Wasm.Value) → Except Trap (BitVec 64)
  | .ok (some (.i64 wire)) => .ok wire
  | .ok _ => .error .typeMismatch
  | .error trap => .error trap

private def wordOfNative : core.result.Result U64 host.error.HostError → Except Trap (BitVec 64)
  | .Ok wire => .ok wire.bv
  | .Err error =>
    .error (.hostError (UInt32.ofNat (Host.Value.minor error.error.bv).toNat)
      (UInt32.ofNat (Host.Value.major error.error.bv).toNat))

private theorem wordOfReply_getter (getter : Except LedgerContext.Error (BitVec 32)) :
    wordOfReply ((getter.mapError GuestContext.errorTrap).map
      (fun bits => some (.i64 (Host.Value.fromU32 bits)))) =
    (getter.mapError GuestContext.errorTrap).map Host.Value.fromU32 := by
  cases getter <;> rfl

/-- The metered dispatcher returns the pinned getter's wire result after both
modeled charges succeed. Its caller begins at an admitted protocol with tracing
disabled. The balance and refill are the Lean meter and Wasmi fuel projections. -/
def MeteredGetter (schedule : Budget.Schedule)
    (getter : Except LedgerContext.Error (BitVec 32))
    (native : Result (core.result.Result U64 host.error.HostError)) : Prop :=
  ∀ (σ : Type) (state : ImportDispatch.MeteredState σ) (settled charged : Budget.Meter),
    Budget.settleWasmiFuel schedule state.meter state.fuel = (.ok (), settled, {}) →
    Budget.bulkCharge schedule settled Budget.CostType.dispatchHostFunction 1 none = (.ok (), charged) →
    ∃ result, native = .ok result ∧
      (ImportDispatch.run (ImportDispatch.ledgerU32 schedule getter) #[]).run state =
        (wordOfNative result, { state with
          meter := charged
          fuel := { total := Budget.availableWasmiFuel schedule charged } })

private theorem of_guest_reply (schedule : Budget.Schedule)
    (getter : Except LedgerContext.Error (BitVec 32))
    (native : Result (core.result.Result U64 host.error.HostError))
    (reply : Except Trap (Option Wasm.Value))
    (guest : reply = (getter.mapError GuestContext.errorTrap).map
      (fun bits => some (.i64 (Host.Value.fromU32 bits))))
    (pinned : ∃ result, native = .ok result ∧ wordOfReply reply = wordOfNative result) :
    MeteredGetter schedule getter native := by
  intro σ state settled charged settlement charge
  obtain ⟨result, checked, agrees⟩ := pinned
  refine ⟨result, checked, ?_⟩
  rw [ImportDispatch.ledgerU32_charged schedule getter state settled charged settlement charge]
  rw [guest, wordOfReply_getter] at agrees
  rw [agrees]

theorem version_metered (schedule : Budget.Schedule) (host : Code.host.Host)
    (info : Option LedgerContext.Info) (aligned : FieldsAgree host info) :
    MeteredGetter schedule (LedgerContext.getLedgerVersion info) (native_ledger_version_entry host) := by
  apply of_guest_reply schedule _ _
    (GuestContext.invoke info none ⟨"x", "2", 0⟩ #[] none {}).result
  · rw [GuestContext.ledger_version_wire]
  · obtain ⟨result, checked, reply⟩ := version_guest_import host info aligned none none {}
    refine ⟨result, checked, ?_⟩
    rw [reply]
    cases result <;> rfl

theorem sequence_metered (schedule : Budget.Schedule) (host : Code.host.Host)
    (info : Option LedgerContext.Info) (aligned : FieldsAgree host info) :
    MeteredGetter schedule (LedgerContext.getLedgerSequence info) (native_ledger_sequence_entry host) := by
  apply of_guest_reply schedule _ _
    (GuestContext.invoke info none ⟨"x", "3", 0⟩ #[] none {}).result
  · rw [GuestContext.ledger_sequence_wire]
  · obtain ⟨result, checked, reply⟩ := sequence_guest_import host info aligned none none {}
    refine ⟨result, checked, ?_⟩
    rw [reply]
    cases result <;> rfl

theorem max_live_until_metered (schedule : Budget.Schedule) (host : Code.host.Host)
    (info : Option LedgerContext.Info) (aligned : DeadlineFieldsAgree host info) :
    MeteredGetter schedule (LedgerContext.getMaxLiveUntilLedger info) (native_max_live_until_ledger_entry host) := by
  apply of_guest_reply schedule _ _
    (GuestContext.invoke info none ⟨"x", "8", 0⟩ #[] none {}).result
  · rw [GuestContext.max_live_until_ledger_wire]
  · obtain ⟨result, checked, reply⟩ := max_live_until_guest_import host info aligned none none {}
    refine ⟨result, checked, ?_⟩
    rw [reply]
    cases result <;> rfl

end NativeLedgerMetered

#audit_soroban_theorem NativeLedgerMetered.version_metered
#audit_soroban_theorem NativeLedgerMetered.sequence_metered
#audit_soroban_theorem NativeLedgerMetered.max_live_until_metered
#audit_soroban_theorem SorobanLean.Host.ImportDispatch.run_enter_trap
#audit_soroban_theorem SorobanLean.Host.ImportDispatch.finish_validation_trap
#audit_soroban_theorem SorobanLean.Host.ImportDispatch.finish_marshal_trap
#audit_soroban_theorem SorobanLean.Host.ImportDispatch.finish_host_error
#audit_soroban_theorem SorobanLean.Host.ImportDispatch.finish_marshaled
#audit_soroban_theorem SorobanLean.Host.ImportDispatch.run_settlement_trap
#audit_soroban_theorem SorobanLean.Host.ImportDispatch.run_dispatch_charge_trap
