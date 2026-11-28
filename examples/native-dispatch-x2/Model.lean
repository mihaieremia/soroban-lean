import NativeDispatchX2.Execution
import SorobanLean.Host.ImportDispatch

namespace NativeDispatchX2

open Aeneas.Std
open NativeBudget.Bridge (costType meter ofMeterResult schedule toWord)
open NativeBudget.DispatchCharge (trapOfMeterError)
open NativeWasmiFuel.Bridge (budgetCounters fromWord meteringEnabled)
open NativeWasmiFuel.Code.store (FuelError)
open NativeFuelSettlement.Code.host.error (HostError)
open SorobanLean Host Budget
open SorobanLean.Wasm (Trap)

def projectState {T σ : Type} (state : Metering.State T) (guest : σ) :
    ImportDispatch.MeteredState σ :=
  ⟨meter state.cell.contents, budgetCounters state.caller.ctx.store.inner.fuel, guest⟩

def observeRun {T σ : Type} (guest : σ) (result : Result (Except Trap (BitVec 64) × Metering.State T)) :
    Result (Except Trap (BitVec 64) × ImportDispatch.MeteredState σ) := do
  let (reply, state) ← result
  .ok (reply, projectState state guest)

def ledgerResult (ledger : NativeLedgerContext.SharedBorrow.Cell) :
    Except LedgerContext.Error (BitVec 32) :=
  match availableVersion ledger with
  | none => .error .internalError
  | some version => .ok version

private theorem pending_result (ledger : NativeLedgerContext.SharedBorrow.Cell) :
    pendingWord ledger = ((ledgerResult ledger).mapError GuestContext.errorTrap).map Value.fromU32 := by
  unfold pendingWord ledgerResult
  cases availableVersion ledger <;> rfl

def settlementCharge {T : Type} (state : Metering.State T) : Except MeterError Unit × Meter :=
  bulkCharge (schedule state.cell.contents) (meter state.cell.contents) CostType.wasmInsnExec
    (budgetCounters state.caller.ctx.store.inner.fuel).consumed none

/-- The native settlement receipt projects the entire updated meter, including
    tracker and shadow state even on a rejected resource charge. -/
theorem settlementCharge_matches {T : Type} (state : Metering.State T) (idle : state.cell.borrowCount = 0) :
    let receipt := Metering.settlementReceipt state
    let charge := settlementCharge state
    receipt.result = ofMeterResult charge.1 ∧ meter receipt.cell.contents = charge.2 ∧
      schedule receipt.cell.contents = schedule state.cell.contents ∧ receipt.cell.borrowCount = 0 := by
  let count := fromWord (budgetCounters state.caller.ctx.store.inner.fuel).consumed
  obtain ⟨next, native, projected, costs⟩ := NativeBudget.Bridge.impl_charge_meter_projection
    state.cell.contents .WasmInsnExec count none
  have amount : toWord count = (budgetCounters state.caller.ctx.store.inner.fuel).consumed := rfl
  simp only [NativeBudget.Bridge.costType_wasmInsnExec, amount, Option.map_none] at native projected
  obtain ⟨held, _, _, written, released, returned⟩ :=
    NativeBudget.RefCellEffects.charge_writes_payload_before_guard_drop state.cell .WasmInsnExec count none idle
  rw [native] at written
  have same := Result.ok_injective written
  change (ofMeterResult (settlementCharge state).1, next) = ((Metering.settlementReceipt state).result, held.contents)
    at same
  change (Metering.settlementReceipt state).cell.contents = held.contents at returned
  change _ ∧ meter (Metering.settlementReceipt state).cell.contents = _ ∧ _ ∧ _
  refine ⟨(congrArg Prod.fst same).symm, ?_, ?_, released⟩
  · exact (congrArg meter returned).trans ((congrArg meter (congrArg Prod.snd same).symm).trans projected)
  · exact (congrArg schedule returned).trans ((congrArg schedule (congrArg Prod.snd same).symm).trans costs)

private theorem settle_fuel_trap (error : MeterError) :
    fuelTrap (Metering.wrapBudgetError (match ofMeterResult (.error error) with
      | .Err native => native
      | .Ok () => NativeBudget.Bridge.failedBorrow)) = trapOfMeterError error := by
  cases error <;> rfl

private theorem fuel_quote (budget : NativeBudget.Code.budget.BudgetImpl) :
    NativeBudget.Code.budget.BudgetImpl.get_wasmi_fuel_remaining budget =
      .ok (.Ok (fromWord (availableWasmiFuel (schedule budget) (meter budget)))) := by
  apply NativeBudget.Bridge.available_wasmi_fuel_matches_host budget (schedule budget) (meter budget) rfl rfl
  rw [← NativeBudget.Bridge.costType_wasmInsnExec]
  rfl

private theorem filled_counters {T : Type} (state : Metering.State T) (amount : UInt64) :
    budgetCounters (Metering.filledCaller state.caller (fromWord amount)).ctx.store.inner.fuel =
      { total := amount } := by
  change ({ consumed := amount - amount, total := amount } : VmFuel) = _
  simp

/-- The composed native receipts agree with the Lean ledger dispatch on the
    result, complete meter, and fuel counters. Production enables metering;
    the modeled metered dispatcher assumes an idle budget cell at entry. -/
theorem run_matches_modeled {T Env σ : Type} (state : Metering.State T) (wrap : FuelError → HostError)
    (wire : Wire Env) (host : NativeLedgerContext.Code.host.Host)
    (ledger : NativeLedgerContext.SharedBorrow.Cell) (guest : σ)
    (enabled : meteringEnabled state.caller.ctx.store) (idle : state.cell.borrowCount = 0) :
    observeRun guest (run state wrap wire host ledger) =
      .ok ((ImportDispatch.run (ImportDispatch.ledgerU32 (schedule state.cell.contents) (ledgerResult ledger))
        #[]).run (projectState state guest)) := by
  let costs := schedule state.cell.contents
  let projected := projectState state guest
  obtain ⟨receiptStatus, settledMeter, settledCosts, settledIdle⟩ := settlementCharge_matches state idle
  rcases settled : settlementCharge state with ⟨status, meterAfterSettlement⟩
  cases status with
  | error error =>
    let nativeError := match ofMeterResult (.error error) with
      | .Err native => native
      | .Ok () => NativeBudget.Bridge.failedBorrow
    have rejected : (Metering.settlementReceipt state).result = .Err nativeError := by
      rw [receiptStatus, settled]
      cases error <;> rfl
    let entry : Metering.EntryReceipt T := ⟨.error (.settlement (Metering.wrapBudgetError nativeError)),
      { state with cell := (Metering.settlementReceipt state).cell }, some (Metering.settlementReceipt state), none⟩
    have entered : Metering.enter state wrap = .ok entry :=
      Metering.enter_settlement_error state wrap enabled _ rejected
    have native := run_stops_on_entry_error state wrap wire host ledger entry entered rfl
    have failure : settleWasmiFuel costs projected.meter projected.fuel =
        (.error error, meterAfterSettlement, projected.fuel) := settleWasmiFuel_failure _ _ _ _ _ settled
    have model := ImportDispatch.run_settlement_trap costs (ImportDispatch.ledgerU32 costs (ledgerResult ledger)) #[]
      projected projected projected error meterAfterSettlement rfl rfl failure
    change _ = Result.ok ((ImportDispatch.run (ImportDispatch.withBudget costs
      (ImportDispatch.ledgerU32 costs (ledgerResult ledger))) #[]).run projected)
    rw [native, model]
    simp [observeRun, entry, entryTrap, nativeError, settle_fuel_trap, projectState, settledMeter, settled]
    cases error <;> exact ⟨rfl, rfl, rfl⟩
  | ok success =>
    cases success
    have accepted : (Metering.settlementReceipt state).result = .Ok () := by
      rw [receiptStatus, settled]
      rfl
    let settledCell := (Metering.settlementReceipt state).cell
    let charge := (NativeBudget.DispatchCharge.run settledCell).2
    have settledFuel : settleWasmiFuel costs projected.meter projected.fuel = (.ok (), meterAfterSettlement, {}) :=
      settleWasmiFuel_success _ _ _ _ settled
    obtain ⟨dispatchStatus, dispatchMeter, dispatchCosts⟩ :=
      NativeBudget.DispatchCharge.matches_modeled_charge settledCell settledIdle
    change (NativeBudget.DispatchCharge.run settledCell).1 =
      (bulkCharge (schedule settledCell.contents) (meter settledCell.contents)
        CostType.dispatchHostFunction 1 none).1.mapError trapOfMeterError at dispatchStatus
    change meter charge.cell.contents =
      (bulkCharge (schedule settledCell.contents) (meter settledCell.contents)
        CostType.dispatchHostFunction 1 none).2 at dispatchMeter
    change schedule charge.cell.contents = schedule settledCell.contents at dispatchCosts
    have meterEq : meter settledCell.contents = meterAfterSettlement := by simpa [settled] using settledMeter
    rw [show schedule settledCell.contents = costs from settledCosts, meterEq] at dispatchStatus dispatchMeter
    rcases charged : bulkCharge costs meterAfterSettlement CostType.dispatchHostFunction 1 none with ⟨status, next⟩
    cases status with
    | error error =>
      let entry : Metering.EntryReceipt T := ⟨.error (.dispatch (trapOfMeterError error)),
        ⟨Metering.resetCaller state.caller, charge.cell⟩, some (Metering.settlementReceipt state), some charge⟩
      have rejected : (NativeBudget.DispatchCharge.run settledCell).1 = .error (trapOfMeterError error) := by
        simpa [charged, Except.mapError] using dispatchStatus
      have entered : Metering.enter state wrap = .ok entry :=
        Metering.enter_dispatch_error state wrap enabled accepted _ rejected
      have native := run_stops_on_entry_error state wrap wire host ledger entry entered rfl
      have model := ImportDispatch.run_dispatch_charge_trap costs
        (ImportDispatch.ledgerU32 costs (ledgerResult ledger)) #[] projected projected projected error
        meterAfterSettlement next rfl rfl settledFuel charged
      change _ = Result.ok ((ImportDispatch.run (ImportDispatch.withBudget costs
        (ImportDispatch.ledgerU32 costs (ledgerResult ledger))) #[]).run projected)
      rw [native, model]
      simp [observeRun, entry, entryTrap, projectState, (Metering.resetCaller_effects state.caller).1,
        dispatchMeter, charged]
      cases error <;> exact ⟨rfl, rfl⟩
    | ok success =>
      cases success
      let entry : Metering.EntryReceipt T := ⟨.ok (),
        ⟨Metering.resetCaller state.caller, charge.cell⟩, some (Metering.settlementReceipt state), some charge⟩
      have admitted : (NativeBudget.DispatchCharge.run settledCell).1 = .ok () := by
        simpa [charged, Except.mapError] using dispatchStatus
      have entered : Metering.enter state wrap = .ok entry :=
        Metering.enter_success state wrap enabled accepted admitted
      obtain ⟨amount, read, native⟩ := run_refills_from_charged_cell state wrap wire host ledger entry entered rfl
      have meterFinal : meter charge.cell.contents = next := by simpa [charged] using dispatchMeter
      have quoted : amount = fromWord (availableWasmiFuel costs next) := by
        rw [fuel_quote, dispatchCosts, show schedule settledCell.contents = costs from settledCosts, meterFinal] at read
        exact core.result.Result.Ok.inj (Result.ok_injective read).symm
      have model := ImportDispatch.ledgerU32_charged costs (ledgerResult ledger) projected
        meterAfterSettlement next settledFuel charged
      rw [native, model, quoted, pending_result]
      simp [observeRun, projectState]
      exact ⟨meterFinal, filled_counters ⟨Metering.resetCaller state.caller, charge.cell⟩ _, rfl⟩

end NativeDispatchX2

#audit_soroban_theorem NativeDispatchX2.settlementCharge_matches
#audit_soroban_theorem NativeDispatchX2.run_matches_modeled
