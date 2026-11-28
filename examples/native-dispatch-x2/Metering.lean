import NativeDispatchX2.FuelSettlement
import NativeDispatchX2.FuelRefill
import NativeBudget.DispatchCharge

namespace NativeDispatchX2.Metering

open Aeneas.Std
open NativeBudget.RefCellEffects (Cell Receipt readFuel)
open NativeBudget.Code.stellar_xdr.generated.contract_cost_type (ContractCostType)
open NativeFuelSettlement.Code.vm.fuel_refillable (FuelRefillable)
open NativeFuelSettlement.Code.budget (Budget)
open NativeFuelSettlement.Code.host.error (HostError)
open NativeWasmiFuel.Code.func.caller (Caller)
open NativeWasmiFuel.Code.store (FuelError)
open NativeWasmiFuel.Bridge (budgetCounters fromWord meteringEnabled withCallerStore withFuel)
open SorobanLean.Wasm (Trap)

structure State (T : Type) where
  caller : Caller T
  cell : Cell

inductive EntryError where
  | settlement (error : HostError)
  | dispatch (trap : Trap)

structure EntryReceipt (T : Type) where
  result : Except EntryError Unit
  next : State T
  settlement : Option Receipt
  charge : Option Receipt

def wrapBudgetError (error : NativeBudget.Code.host.error.HostError) : HostError :=
  ⟨error.error.1.val.toNat * 2^32 + error.error.2.val.toNat⟩

def settlementReceipt {T : Type} (state : State T) : Receipt :=
  let count := fromWord (budgetCounters state.caller.ctx.store.inner.fuel).consumed
  NativeBudget.RefCellEffects.run state.cell ContractCostType.WasmInsnExec count none

def resetCaller {T : Type} (caller : Caller T) : Caller T :=
  withCallerStore caller (withFuel caller.ctx.store { remaining := 0#u64, total := 0#u64 })

private theorem settle_enabled {T : Type} (state : State T) (wrap : FuelError → HostError)
    (enabled : meteringEnabled state.caller.ctx.store) :
    NativeFuelSettlement.Linked.settleWithRefCell state.caller.ctx.store state.cell wrap =
      .ok (match (settlementReceipt state).result with
        | .Err error => (.Err (wrapBudgetError error), state.caller.ctx.store, (settlementReceipt state).cell)
        | .Ok () => (.Ok (), (resetCaller state.caller).ctx.store, (settlementReceipt state).cell)) :=
  NativeFuelSettlement.Linked.settleWithRefCell_enabled state.caller.ctx.store state.cell wrap enabled

def enter {T : Type} (state : State T) (wrap : FuelError → HostError) :
    Result (EntryReceipt T) := do
  let (status, store, cell) ← NativeFuelSettlement.Linked.settleWithRefCell state.caller.ctx.store state.cell wrap
  let next : State T := ⟨withCallerStore state.caller store, cell⟩
  let receipt := if meteringEnabled state.caller.ctx.store then some (settlementReceipt state) else none
  match status with
  | .Err error => .ok ⟨.error (.settlement error), next, receipt, none⟩
  | .Ok () =>
    let (status, charge) := NativeBudget.DispatchCharge.run next.cell
    .ok ⟨status.mapError EntryError.dispatch, {next with cell := charge.cell}, receipt, some charge⟩

theorem enter_disabled {T : Type} (state : State T) (wrap : FuelError → HostError)
    (disabled : ¬ meteringEnabled state.caller.ctx.store) :
    enter state wrap = .ok ⟨.error (.settlement (wrap .FuelMeteringDisabled)), state, none, none⟩ := by
  rw [enter, NativeFuelSettlement.Linked.settleWithRefCell_disabled _ _ _ disabled, bind_ok]
  simp only [disabled]
  cases state
  rfl

theorem enter_settlement_error {T : Type} (state : State T) (wrap : FuelError → HostError)
    (enabled : meteringEnabled state.caller.ctx.store)
    (error : NativeBudget.Code.host.error.HostError)
    (rejected : (settlementReceipt state).result = .Err error) :
    let receipt := settlementReceipt state
    enter state wrap = .ok
      ⟨.error (.settlement (wrapBudgetError error)), {state with cell := receipt.cell}, some receipt, none⟩ := by
  rw [enter, settle_enabled state wrap enabled, rejected, bind_ok]
  simp [enabled, withCallerStore]

theorem enter_settlement_contended {T : Type} (state : State T) (wrap : FuelError → HostError)
    (enabled : meteringEnabled state.caller.ctx.store) (busy : state.cell.borrowCount ≠ 0) :
    (settlementReceipt state).beforeDrop = none ∧
      enter state wrap = .ok ⟨.error (.settlement (wrapBudgetError NativeBudget.Bridge.failedBorrow)),
        state, some (settlementReceipt state), none⟩ := by
  have receipt : settlementReceipt state = ⟨.Err NativeBudget.Bridge.failedBorrow, none, state.cell⟩ :=
    NativeBudget.RefCellEffects.contention_skips_charge_and_drop _ _ _ _ busy
  refine ⟨congrArg Receipt.beforeDrop receipt, ?_⟩
  rw [enter_settlement_error _ _ enabled _ (congrArg Receipt.result receipt)]
  cases state
  simp [receipt]

theorem enter_dispatch {T : Type} (state : State T) (wrap : FuelError → HostError)
    (enabled : meteringEnabled state.caller.ctx.store)
    (settled : (settlementReceipt state).result = .Ok ()) :
    let receipt := settlementReceipt state
    let (status, charge) := NativeBudget.DispatchCharge.run receipt.cell
    enter state wrap = .ok ⟨status.mapError EntryError.dispatch,
      ⟨resetCaller state.caller, charge.cell⟩, some receipt, some charge⟩ := by
  rw [enter, settle_enabled state wrap enabled, settled, bind_ok]
  simp only [enabled, ite_true]
  rfl

theorem enter_success {T : Type} (state : State T) (wrap : FuelError → HostError)
    (enabled : meteringEnabled state.caller.ctx.store)
    (settled : (settlementReceipt state).result = .Ok ())
    (charged : (NativeBudget.DispatchCharge.run (settlementReceipt state).cell).1 = .ok ()) :
    let receipt := settlementReceipt state
    let charge := (NativeBudget.DispatchCharge.run receipt.cell).2
    enter state wrap = .ok ⟨.ok (), ⟨resetCaller state.caller, charge.cell⟩, some receipt, some charge⟩ := by
  rw [enter_dispatch state wrap enabled settled]
  change Result.ok (⟨(NativeBudget.DispatchCharge.run (settlementReceipt state).cell).1.mapError
    EntryError.dispatch, _, _, _⟩ : EntryReceipt T) = _
  rw [charged]
  rfl

theorem enter_dispatch_error {T : Type} (state : State T) (wrap : FuelError → HostError)
    (enabled : meteringEnabled state.caller.ctx.store)
    (settled : (settlementReceipt state).result = .Ok ()) (trap : Trap)
    (rejected : (NativeBudget.DispatchCharge.run (settlementReceipt state).cell).1 = .error trap) :
    let receipt := settlementReceipt state
    let charge := (NativeBudget.DispatchCharge.run receipt.cell).2
    enter state wrap = .ok
      ⟨.error (.dispatch trap), ⟨resetCaller state.caller, charge.cell⟩, some receipt, some charge⟩ := by
  rw [enter_dispatch state wrap enabled settled]
  change Result.ok (⟨(NativeBudget.DispatchCharge.run (settlementReceipt state).cell).1.mapError
    EntryError.dispatch, _, _, _⟩ : EntryReceipt T) = _
  rw [rejected]
  rfl

theorem enter_invokes {T : Type} (state : State T) (wrap : FuelError → HostError)
    (entry : EntryReceipt T) (entered : enter state wrap = .ok entry) (invokes : entry.result = .ok ()) :
    meteringEnabled state.caller.ctx.store ∧ (settlementReceipt state).result = .Ok () ∧
      (NativeBudget.DispatchCharge.run (settlementReceipt state).cell).1 = .ok () := by
  by_cases enabled : meteringEnabled state.caller.ctx.store
  · cases settled : (settlementReceipt state).result with
    | Err error =>
      have rejected := enter_settlement_error state wrap enabled error settled
      have same := Result.ok_injective (rejected.symm.trans entered)
      rw [← same] at invokes
      cases invokes
    | Ok success =>
      cases success
      refine ⟨enabled, rfl, ?_⟩
      have exactEntry := enter_dispatch state wrap enabled settled
      have same := Result.ok_injective (exactEntry.symm.trans entered)
      have status := congrArg EntryReceipt.result same
      change (NativeBudget.DispatchCharge.run (settlementReceipt state).cell).1.mapError
        EntryError.dispatch = entry.result at status
      rw [invokes] at status
      cases charged : (NativeBudget.DispatchCharge.run (settlementReceipt state).cell).1 with
      | error trap =>
        rw [charged] at status
        cases status
      | ok success =>
        cases success
        rfl
  · have rejected := enter_disabled state wrap enabled
    have same := Result.ok_injective (rejected.symm.trans entered)
    rw [← same] at invokes
    cases invokes

theorem resetCaller_effects {T : Type} (caller : Caller T) :
    budgetCounters (resetCaller caller).ctx.store.inner.fuel = {} ∧
    (resetCaller caller).ctx.store.inner.store_idx = caller.ctx.store.inner.store_idx ∧
    (resetCaller caller).ctx.store.data = caller.ctx.store.data ∧
    (resetCaller caller).«instance» = caller.«instance» := by
  refine ⟨?_, rfl, rfl, rfl⟩
  change ({ consumed := 0 - 0, total := 0 } : SorobanLean.Host.Budget.VmFuel) = {}
  simp

theorem resetCaller_matches_native {T : Type} (caller : Caller T)
    (enabled : meteringEnabled caller.ctx.store) :
    Caller.reset_fuel caller = .ok (.Ok (), resetCaller caller,
      fun caller' => withCallerStore caller caller'.ctx.store) := by
  rw [NativeWasmiFuel.Bridge.caller_reset_fuel_matches,
    NativeWasmiFuel.Bridge.store_reset_fuel_matches, ite_eq_left enabled, bind_ok]
  rfl

private def readCounter (wrap : FuelError → HostError) (value : Result (Option U64)) :
    Result (core.result.Result U64 HostError) := do
  let read ← value
  .ok (match read with
    | none => .Err (wrap .FuelMeteringDisabled)
    | some amount => .Ok amount)

private def refillReaders {T : Type} (wrap : FuelError → HostError) : FuelRefillable (Caller T) where
  fuel_consumed := fun caller => readCounter wrap (Caller.fuel_consumed caller)
  fuel_total := fun caller => readCounter wrap (Caller.fuel_total caller)
  add_fuel := fun caller amount => do
    let (status, updated, _) ← Caller.add_fuel caller amount
    .ok (match status with
      | .Ok () => (.Ok (), updated)
      | .Err error => (.Err (wrap error), updated))
  reset_fuel := fun _ => .fail .undef
  is_clean := fun _ => .fail .undef
  add_fuel_to_vm := fun _ _ => .fail .undef
  return_fuel_to_host := fun _ _ => .fail .undef

private def refillOps {T : Type} (wrap : FuelError → HostError) : FuelRefillable (Caller T) :=
  { refillReaders wrap with is_clean := FuelRefillable.is_clean.default (refillReaders wrap) }

private def fuelSupply (cell : Cell) : Result (core.result.Result U64 HostError) := do
  let (result, _) ← readFuel cell
  .ok (match result with | .Ok amount => .Ok amount | .Err error => .Err (wrapBudgetError error))

private def budgetForRefill (cell : Cell) : Budget :=
  { charge := fun _ _ _ => .fail .undef, available := fuelSupply cell }

def filledCaller {T : Type} (caller : Caller T) (amount : U64) : Caller T :=
  withCallerStore caller (withFuel caller.ctx.store { remaining := amount, total := amount })

/-- Call the extracted Soroban refill with the Wasmi caller and budget query
    backed by the receipt's live post-charge cell. -/
def refill {T : Type} (state : State T) (wrap : FuelError → HostError) :
    Result (core.result.Result Unit HostError × State T) := do
  let (status, caller) ← FuelRefillable.add_fuel_to_vm.default
    (refillOps wrap) state.caller (budgetForRefill state.cell)
  .ok (status, {state with caller})

theorem refill_enabled_clean {T : Type} (state : State T) (wrap : FuelError → HostError)
    (enabled : meteringEnabled state.caller.ctx.store)
    (clean : budgetCounters state.caller.ctx.store.inner.fuel = {}) :
    refill state wrap = Aeneas.Std.bind (NativeBudget.Code.budget.Budget.get_wasmi_fuel_remaining state.cell)
      (fun result => match result with
        | .Ok amount => .ok (.Ok (), {state with caller := filledCaller state.caller amount})
        | .Err error => .ok (.Err (wrapBudgetError error), state)) := by
  have relation := NativeFuelSettlement.Refill.caller_refill state.caller wrap (fuelSupply state.cell)
  unfold refill
  rw [show FuelRefillable.add_fuel_to_vm.default (refillOps wrap) state.caller (budgetForRefill state.cell) = _
    from relation, ite_eq_left enabled]
  change Aeneas.Std.bind
    (if budgetCounters state.caller.ctx.store.inner.fuel = {} then
      Aeneas.Std.bind (fuelSupply state.cell) fun
        | .Ok amount => .ok (core.result.Result.Ok (), filledCaller state.caller amount)
        | .Err error => .ok (core.result.Result.Err error, state.caller)
    else _) _ = _
  rw [ite_eq_left clean, fuelSupply,
    NativeBudget.RefCellEffects.readFuel_matches_native_and_preserves_cell]
  repeat rw [Aeneas.Std.bind_assoc]
  apply congrArg (Aeneas.Std.bind (NativeBudget.Code.budget.Budget.get_wasmi_fuel_remaining state.cell))
  funext result
  cases result <;> simp [bind_ok, filledCaller]

theorem refill_after_entry {T : Type} (state : State T) (wrap : FuelError → HostError)
    (entry : EntryReceipt T) (entered : enter state wrap = .ok entry) (invokes : entry.result = .ok ()) :
    let receipt := settlementReceipt state
    let charge := (NativeBudget.DispatchCharge.run receipt.cell).2
    let next : State T := ⟨resetCaller state.caller, charge.cell⟩
    refill entry.next wrap = Aeneas.Std.bind (NativeBudget.Code.budget.Budget.get_wasmi_fuel_remaining charge.cell)
      (fun result => match result with
        | .Ok amount => .ok (.Ok (), {next with caller := filledCaller next.caller amount})
        | .Err error => .ok (.Err (wrapBudgetError error), next)) := by
  obtain ⟨enabled, settled, charged⟩ := enter_invokes state wrap entry entered invokes
  rw [enter_success state wrap enabled settled charged] at entered
  cases Result.ok_injective entered
  exact refill_enabled_clean _ _ enabled (resetCaller_effects state.caller).1

end NativeDispatchX2.Metering

#audit_soroban_theorem NativeDispatchX2.Metering.enter_disabled
#audit_soroban_theorem NativeDispatchX2.Metering.enter_settlement_error
#audit_soroban_theorem NativeDispatchX2.Metering.enter_settlement_contended
#audit_soroban_theorem NativeDispatchX2.Metering.enter_dispatch
#audit_soroban_theorem NativeDispatchX2.Metering.enter_success
#audit_soroban_theorem NativeDispatchX2.Metering.enter_dispatch_error
#audit_soroban_theorem NativeDispatchX2.Metering.enter_invokes
#audit_soroban_theorem NativeDispatchX2.Metering.resetCaller_effects
#audit_soroban_theorem NativeDispatchX2.Metering.resetCaller_matches_native
#audit_soroban_theorem NativeDispatchX2.Metering.refill_enabled_clean
#audit_soroban_theorem NativeDispatchX2.Metering.refill_after_entry
