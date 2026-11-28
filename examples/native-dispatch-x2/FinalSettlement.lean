import NativeDispatchX2.Dispatcher
import NativeWasmiExport

namespace NativeDispatchX2.FinalSettlement

open Aeneas.Std
open NativeFuelSettlement.Code.host.error (HostError)
open NativeWasmiFuel.Bridge (budgetCounters meteringEnabled withCallerStore)
open NativeBudget.Bridge (meter schedule)
open NativeWasmiExport (pack wasmResult)
open NativeWasmiExport.Code.vm (ExportFailure proof_export_finish proof_export_write_i64)
open SorobanLean Host Budget Wasm

abbrev CallResult := core.result.Result Aeneas.Std.I64 ExportFailure
abbrev ExportResult := core.result.Result Aeneas.Std.U64 Aeneas.Std.U64

/-- Keep the same error type and code that the dispatcher receipt exposes. -/
def settlementWord (error : HostError) : Aeneas.Std.U64 :=
  pack ⟨UInt32.ofNat (error.code / 2^32), UInt32.ofNat error.code⟩

def settlementStatus : core.result.Result Unit HostError →
    core.result.Result Unit Aeneas.Std.U64
  | .Ok () => .Ok ()
  | .Err error => .Err (settlementWord error)

/-- Run the checked native store settlement on the exact terminal store and
budget cell, then resolve the pending result with the extracted Soroban tail. -/
def finish {T : Type} (terminal : Metering.State T) (pending : CallResult) :
    Result (ExportResult × Metering.State T) := do
  let (settled, store, cell) ← NativeFuelSettlement.Linked.settleWithRefCell
    terminal.caller.ctx.store terminal.cell wrapFuelError
  let reply ← proof_export_finish (settlementStatus settled) pending
  .ok (reply, ⟨withCallerStore terminal.caller store, cell⟩)

/-- The native Wasmi writer and host-error trap adapter for the x/2 wrapper's
i64 result or Soroban host trap. -/
def pendingCall : Except Trap (BitVec 64) → Result CallResult
  | .ok word => do
    let written ← proof_export_write_i64 ⟨word⟩
    .ok (.Ok written)
  | .error (.hostError kind code) => .ok (.Err (.Host (pack ⟨kind, code⟩)))
  | .error _ => .fail .undef

/-- Compose with the x/2 dispatcher for a caller that reaches the export
boundary without another fuel debit or budget-cell update. More general
callers can use `finish` with the state after their remaining Wasm steps. -/
def runAndFinish {T Env : Type} (state : Metering.State T) (wire : Wire Env)
    (host : NativeLedgerContext.Code.host.Host) (ledger : NativeLedgerContext.SharedBorrow.Cell) :
    Result (ExportResult × Metering.State T) := do
  let (reply, terminal) ← run state wrapFuelError wire host ledger
  let pending ← pendingCall reply
  finish terminal pending

private theorem settle_enabled {T : Type} (terminal : Metering.State T)
    (enabled : meteringEnabled terminal.caller.ctx.store) :
    NativeFuelSettlement.Linked.settleWithRefCell terminal.caller.ctx.store terminal.cell wrapFuelError =
      .ok (match (Metering.settlementReceipt terminal).result with
        | .Err cause => (.Err (Metering.wrapBudgetError cause), terminal.caller.ctx.store,
            (Metering.settlementReceipt terminal).cell)
        | .Ok () => (.Ok (), (Metering.resetCaller terminal.caller).ctx.store,
            (Metering.settlementReceipt terminal).cell)) :=
  NativeFuelSettlement.Linked.settleWithRefCell_enabled terminal.caller.ctx.store terminal.cell wrapFuelError enabled

theorem finish_disabled {T : Type} (terminal : Metering.State T) (pending : CallResult)
    (disabled : ¬ meteringEnabled terminal.caller.ctx.store) :
    finish terminal pending = .ok (.Err (settlementWord (wrapFuelError .FuelMeteringDisabled)), terminal) := by
  rw [finish, NativeFuelSettlement.Linked.settleWithRefCell_disabled _ _ _ disabled, bind_ok]
  change Aeneas.Std.bind (proof_export_finish (.Err (settlementWord (wrapFuelError .FuelMeteringDisabled))) pending)
    (fun reply => .ok (reply, (⟨withCallerStore terminal.caller terminal.caller.ctx.store, terminal.cell⟩ :
      Metering.State T))) = _
  rw [NativeWasmiExport.settlement_failure_overrides, bind_ok]
  cases terminal
  rfl

/-- A rejected final charge supersedes any pending Wasm or host result. The
budget cell retains the native charge attempt's state, while the store is retained. -/
theorem finish_charge_failure {T : Type} (terminal : Metering.State T) (pending : CallResult)
    (enabled : meteringEnabled terminal.caller.ctx.store)
    (error : NativeBudget.Code.host.error.HostError)
    (failed : (Metering.settlementReceipt terminal).result = .Err error) :
    finish terminal pending = .ok (.Err (settlementWord (Metering.wrapBudgetError error)),
      { terminal with cell := (Metering.settlementReceipt terminal).cell }) := by
  rw [finish, settle_enabled terminal enabled, failed, bind_ok]
  change Aeneas.Std.bind (proof_export_finish (.Err (settlementWord (Metering.wrapBudgetError error))) pending)
    (fun reply => .ok (reply, (⟨withCallerStore terminal.caller terminal.caller.ctx.store,
      (Metering.settlementReceipt terminal).cell⟩ : Metering.State T))) = _
  rw [NativeWasmiExport.settlement_failure_overrides, bind_ok]
  cases terminal
  rfl

def afterSuccess {T : Type} (terminal : Metering.State T) : Metering.State T :=
  ⟨Metering.resetCaller terminal.caller, (Metering.settlementReceipt terminal).cell⟩

theorem finish_charge_success {T : Type} (terminal : Metering.State T) (pending : CallResult)
    (enabled : meteringEnabled terminal.caller.ctx.store)
    (charged : (Metering.settlementReceipt terminal).result = .Ok ()) :
    finish terminal pending =
      Aeneas.Std.bind (proof_export_finish (.Ok ()) pending)
        (fun reply => .ok (reply, afterSuccess terminal)) := by
  simp only [finish, settle_enabled terminal enabled, charged, bind_ok, settlementStatus]
  rfl

/-- Only consumed fuel enters the host meter. Success clears the Wasmi
counters and retains the identity, data, and instance of the caller's store. -/
theorem accepted_settlement_effects {T : Type} (terminal : Metering.State T)
    (idle : terminal.cell.borrowCount = 0)
    (accepted : (Metering.settlementReceipt terminal).result = .Ok ()) :
    let next := afterSuccess terminal
    let fuel := budgetCounters terminal.caller.ctx.store.inner.fuel
    let costs := schedule terminal.cell.contents
    let charge := bulkCharge costs (meter terminal.cell.contents) .wasmInsnExec fuel.consumed none
    charge.1 = .ok () ∧
    meter next.cell.contents = charge.2 ∧ schedule next.cell.contents = costs ∧ next.cell.borrowCount = 0 ∧
    next.caller.ctx.store.inner.fuel = { remaining := 0#u64, total := 0#u64 } ∧
    budgetCounters next.caller.ctx.store.inner.fuel = {} ∧
    next.caller.ctx.store.inner.store_idx = terminal.caller.ctx.store.inner.store_idx ∧
    next.caller.ctx.store.data = terminal.caller.ctx.store.data ∧ next.caller.«instance» = terminal.caller.«instance» := by
  obtain ⟨status, budget, costs, released⟩ := settlementCharge_matches terminal idle
  have charged : (settlementCharge terminal).1 = .ok () := by
    rw [accepted] at status
    cases response : (settlementCharge terminal).1 with
    | error cause =>
      rw [response] at status
      cases cause <;> contradiction
    | ok success => cases success; rfl
  exact ⟨charged, budget, costs, released, rfl, Metering.resetCaller_effects terminal.caller⟩

/-- The final step observes the caller refilled from the dispatch charge's
own cell, with the original x/2 value or trap. -/
theorem admitted_dispatch_uses_refilled_store {T Env : Type} (state : Metering.State T) (wire : Wire Env)
    (host : NativeLedgerContext.Code.host.Host) (ledger : NativeLedgerContext.SharedBorrow.Cell)
    (entry : Metering.EntryReceipt T) (entered : Metering.enter state wrapFuelError = .ok entry)
    (admitted : entry.result = .ok ()) :
    let charged := (NativeBudget.DispatchCharge.run (Metering.settlementReceipt state).cell).2.cell
    ∃ amount,
      NativeBudget.Code.budget.BudgetImpl.get_wasmi_fuel_remaining charged.contents = .ok (.Ok amount) ∧
      runAndFinish state wire host ledger =
        Aeneas.Std.bind (pendingCall (pendingWord ledger))
          (finish ⟨Metering.filledCaller (Metering.resetCaller state.caller) amount, charged⟩) := by
  obtain ⟨amount, quoted, dispatched⟩ :=
    run_refills_from_charged_cell state wrapFuelError wire host ledger entry entered admitted
  refine ⟨amount, quoted, ?_⟩
  rw [runAndFinish, dispatched, bind_ok]
  rfl

theorem dispatch_then_return {T Env : Type} (state terminal : Metering.State T) (wire : Wire Env)
    (host : NativeLedgerContext.Code.host.Host) (ledger : NativeLedgerContext.SharedBorrow.Cell)
    (word : BitVec 64) (valid : ValueIntegrity.isGood word = true)
    (dispatched : run state wrapFuelError wire host ledger = .ok (.ok word, terminal))
    (enabled : meteringEnabled terminal.caller.ctx.store)
    (charged : (Metering.settlementReceipt terminal).result = .Ok ()) :
    runAndFinish state wire host ledger = .ok (.Ok ⟨word⟩, afterSuccess terminal) := by
  rw [runAndFinish, dispatched, bind_ok]
  change Aeneas.Std.bind (pendingCall (.ok word)) (finish terminal) = _
  simp only [pendingCall, bind_ok, NativeWasmiExport.dynamic_write_preserves_word,
    finish_charge_success terminal _ enabled charged, NativeWasmiExport.accepts_written_i64, valid, ite_true]

theorem dispatch_then_propagate_host_error {T Env : Type} (state terminal : Metering.State T) (wire : Wire Env)
    (host : NativeLedgerContext.Code.host.Host) (ledger : NativeLedgerContext.SharedBorrow.Cell)
    (kind code : UInt32)
    (dispatched : run state wrapFuelError wire host ledger = .ok (.error (.hostError kind code), terminal))
    (enabled : meteringEnabled terminal.caller.ctx.store)
    (charged : (Metering.settlementReceipt terminal).result = .Ok ()) :
    runAndFinish state wire host ledger = .ok (.Err (pack ⟨kind, code⟩), afterSuccess terminal) := by
  rw [runAndFinish, dispatched, bind_ok]
  change Aeneas.Std.bind (pendingCall (.error (.hostError kind code))) (finish terminal) = _
  simp only [pendingCall, bind_ok, finish_charge_success terminal _ enabled charged,
    NativeWasmiExport.forwards_host_trap]

private theorem canonical_u32_valid (bits : BitVec 32) :
    ValueIntegrity.isGood (Value.fromU32 bits) = true := by
  simp [ValueIntegrity.isGood, Value.fromU32, Value.Tag.u32Val]

/-- A successfully settled x/2 export preserves the canonical U32, or
propagates the original ledger host error if it could not read that value. -/
theorem finish_pending_version {T : Type} (terminal : Metering.State T)
    (ledger : NativeLedgerContext.SharedBorrow.Cell) (enabled : meteringEnabled terminal.caller.ctx.store)
    (charged : (Metering.settlementReceipt terminal).result = .Ok ()) :
    Aeneas.Std.bind (pendingCall (pendingWord ledger)) (finish terminal) =
      .ok ((match availableVersion ledger with
        | some bits => .Ok ⟨Value.fromU32 bits⟩
        | none => .Err (pack ⟨2, 7⟩)), afterSuccess terminal) := by
  cases available : availableVersion ledger with
  | none =>
    simp only [pendingWord, available, pendingCall, bind_ok, finish_charge_success terminal _ enabled charged,
      NativeWasmiExport.forwards_host_trap]
  | some bits =>
    simp only [pendingWord, available, pendingCall, bind_ok, NativeWasmiExport.dynamic_write_preserves_word,
      finish_charge_success terminal _ enabled charged, NativeWasmiExport.accepts_written_i64,
      canonical_u32_valid, ite_true]

theorem dispatch_then_charge_failure {T Env : Type} (state terminal : Metering.State T) (wire : Wire Env)
    (host : NativeLedgerContext.Code.host.Host) (ledger : NativeLedgerContext.SharedBorrow.Cell)
    (reply : Except Trap (BitVec 64)) (pending : CallResult)
    (dispatched : run state wrapFuelError wire host ledger = .ok (reply, terminal))
    (classified : pendingCall reply = .ok pending)
    (enabled : meteringEnabled terminal.caller.ctx.store)
    (error : NativeBudget.Code.host.error.HostError)
    (failed : (Metering.settlementReceipt terminal).result = .Err error) :
    runAndFinish state wire host ledger = .ok (.Err (settlementWord (Metering.wrapBudgetError error)),
      { terminal with cell := (Metering.settlementReceipt terminal).cell }) := by
  rw [runAndFinish, dispatched, bind_ok]
  change Aeneas.Std.bind (pendingCall reply) (finish terminal) = _
  rw [classified, bind_ok, finish_charge_failure terminal _ enabled error failed]

end NativeDispatchX2.FinalSettlement

#audit_soroban_theorem NativeDispatchX2.FinalSettlement.finish_disabled
#audit_soroban_theorem NativeDispatchX2.FinalSettlement.finish_charge_failure
#audit_soroban_theorem NativeDispatchX2.FinalSettlement.finish_charge_success
#audit_soroban_theorem NativeDispatchX2.FinalSettlement.accepted_settlement_effects
#audit_soroban_theorem NativeDispatchX2.FinalSettlement.admitted_dispatch_uses_refilled_store
#audit_soroban_theorem NativeDispatchX2.FinalSettlement.dispatch_then_return
#audit_soroban_theorem NativeDispatchX2.FinalSettlement.dispatch_then_propagate_host_error
#audit_soroban_theorem NativeDispatchX2.FinalSettlement.finish_pending_version
#audit_soroban_theorem NativeDispatchX2.FinalSettlement.dispatch_then_charge_failure
