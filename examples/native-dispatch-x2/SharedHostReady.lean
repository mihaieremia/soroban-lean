import NativeDispatchX2.SharedHost

namespace NativeDispatchX2.SharedHostReady

open Aeneas.Std
open NativeBudget.Bridge (schedule)
open NativeWasmiFuel.Bridge (meteringEnabled)
open NativeDispatchX2.SharedHost

private theorem dispatch_cell_ready (cell : BudgetCell) (idle : cell.borrowCount = 0) :
    let next := (NativeBudget.DispatchCharge.run cell).2.cell
    next.borrowCount = 0 ∧ schedule next.contents = schedule cell.contents := by
  obtain ⟨_, _, _, _, released, _⟩ := NativeBudget.RefCellEffects.charge_writes_payload_before_guard_drop
    cell NativeBudget.DispatchChargeMir.kind NativeBudget.DispatchChargeMir.iterations none idle
  exact ⟨released, (NativeBudget.DispatchCharge.matches_modeled_charge cell idle).2.2⟩

/-- Entry settlement, dispatch charging, and optional refill preserve the
engine and schedule and release their budget guard on every returned reply. -/
theorem run_ready {T Env : Type} (state next : Metering.State T) (wire : Wire Env)
    (host : NativeLedgerContext.Code.host.Host) (ledger : LedgerCell) (reply : Reply)
    (enabled : meteringEnabled state.caller.ctx.store) (idle : state.cell.borrowCount = 0)
    (ran : run state wrapFuelError wire host ledger = .ok (reply, next)) :
    next.caller.ctx.store.inner.engine = state.caller.ctx.store.inner.engine ∧
      next.cell.borrowCount = 0 ∧ schedule next.cell.contents = schedule state.cell.contents := by
  let settlement := Metering.settlementReceipt state
  have receipt := settlementCharge_matches state idle
  have settledIdle : settlement.cell.borrowCount = 0 := receipt.2.2.2
  have settledCosts : schedule settlement.cell.contents = schedule state.cell.contents := receipt.2.2.1
  cases settled : settlement.result with
  | Err error =>
    let entry : Metering.EntryReceipt T :=
      ⟨.error (.settlement (Metering.wrapBudgetError error)), {state with cell := settlement.cell},
        some settlement, none⟩
    have entered : Metering.enter state wrapFuelError = .ok entry :=
      Metering.enter_settlement_error state wrapFuelError enabled error settled
    have stopped := run_stops_on_entry_error state wrapFuelError wire host ledger entry entered rfl
    rw [stopped] at ran
    have same : entry.next = next := congrArg Prod.snd (Result.ok_injective ran)
    rw [← same]
    exact ⟨rfl, settledIdle, settledCosts⟩
  | Ok accepted =>
    cases accepted
    let charged := (NativeBudget.DispatchCharge.run settlement.cell).2
    have chargeReady := dispatch_cell_ready settlement.cell settledIdle
    have chargeIdle : charged.cell.borrowCount = 0 := chargeReady.1
    have chargeCosts : schedule charged.cell.contents = schedule state.cell.contents :=
      chargeReady.2.trans settledCosts
    cases status : (NativeBudget.DispatchCharge.run settlement.cell).1 with
    | error trap =>
      let entry : Metering.EntryReceipt T :=
        ⟨.error (.dispatch trap), ⟨Metering.resetCaller state.caller, charged.cell⟩,
          some settlement, some charged⟩
      have entered : Metering.enter state wrapFuelError = .ok entry :=
        Metering.enter_dispatch_error state wrapFuelError enabled settled trap status
      have stopped := run_stops_on_entry_error state wrapFuelError wire host ledger entry entered rfl
      rw [stopped] at ran
      have same : entry.next = next := congrArg Prod.snd (Result.ok_injective ran)
      rw [← same]
      exact ⟨rfl, chargeIdle, chargeCosts⟩
    | ok admitted =>
      cases admitted
      let entry : Metering.EntryReceipt T :=
        ⟨.ok (), ⟨Metering.resetCaller state.caller, charged.cell⟩, some settlement, some charged⟩
      have entered : Metering.enter state wrapFuelError = .ok entry :=
        Metering.enter_success state wrapFuelError enabled settled status
      obtain ⟨amount, _, refilled⟩ :=
        run_refills_from_charged_cell state wrapFuelError wire host ledger entry entered rfl
      rw [refilled] at ran
      have same : (⟨Metering.filledCaller (Metering.resetCaller state.caller) amount, charged.cell⟩ :
          Metering.State T) = next := congrArg Prod.snd (Result.ok_injective ran)
      rw [← same]
      exact ⟨rfl, chargeIdle, chargeCosts⟩

/-- Replacing the live Host data with the resulting budget cell preserves the
receipt's enabled engine and its settled schedule and borrow flag. -/
theorem runShared_ready {Env : Type} (caller : Caller) (wire : Wire Env) (reply : Reply) (final : Caller)
    (enabled : meteringEnabled caller.ctx.store) (idle : (budgetCell caller.ctx.store.data).borrowCount = 0)
    (live : 0 < caller.ctx.store.data.strong)
    (room : caller.ctx.store.data.strong + NativeDispatchRc.Pinned.cloneStep < 2^NativeDispatchRc.Pinned.pointerWidth)
    (ran : runShared caller wire = .ok (reply, final)) :
    meteringEnabled final.ctx.store ∧ (budgetCell final.ctx.store.data).borrowCount = 0 ∧
      schedule (budgetCell final.ctx.store.data).contents =
        schedule (budgetCell caller.ctx.store.data).contents := by
  let state := meteringState caller
  let ledger := ledgerCell caller.ctx.store.data
  have observed := run_matches_modeled state wrapFuelError wire (getterHost ledger) ledger () enabled idle
  cases receipt : run state wrapFuelError wire (getterHost ledger) ledger using Result.cases with
  | vis | div => simp [observeRun, receipt] at observed
  | ret pair =>
    rcases pair with ⟨returned, next⟩
    obtain ⟨written, wrote, store, _, _, _, _, _, cell, _⟩ :=
      runShared_writeback caller wire live room returned next receipt
    have same : written = final := congrArg Prod.snd (Result.ok_injective (wrote.symm.trans ran))
    have ready := run_ready state next wire (getterHost ledger) ledger returned enabled idle receipt
    rw [← same]
    constructor
    · rw [store]
      change next.caller.ctx.store.inner.engine.inner.config.consume_fuel = true
      rw [ready.1]
      exact enabled
    · rw [cell]
      exact ready.2

end NativeDispatchX2.SharedHostReady

#audit_soroban_theorem NativeDispatchX2.SharedHostReady.run_ready
#audit_soroban_theorem NativeDispatchX2.SharedHostReady.runShared_ready
