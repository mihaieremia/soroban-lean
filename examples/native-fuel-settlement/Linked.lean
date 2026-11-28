import SorobanLean
import NativeFuelSettlement.Bridge
import NativeWasmiFuel.Bridge
import NativeBudget.RefCellEffects

namespace NativeFuelSettlement.Linked

open Aeneas.Std
open Code.vm.fuel_refillable (FuelRefillable)
open Code.host.error (HostError)
open Code.budget (Budget)
open NativeWasmiFuel.Code.store (Store FuelError)
open NativeBudget.Code.budget (BudgetImpl)
open NativeBudget.Code.stellar_xdr.generated.contract_cost_type (ContractCostType)
open NativeBudget.RefCellEffects (Cell)
open NativeWasmiFuel.Bridge (budgetCounters meteringEnabled withFuel)
open SorobanLean.Host.Budget

private def fromWord (word : UInt64) : U64 := ⟨word.toBitVec⟩

private def wrapResult (wrap : E → HostError) : core.result.Result T E →
    core.result.Result T HostError
  | .Ok value => .Ok value
  | .Err error => .Err (wrap error)

private def encodeCharge (wrap : MeterError → HostError) :
    Except MeterError Unit → core.result.Result Unit HostError
  | .ok value => .Ok value
  | .error error => .Err (wrap error)

/-- Bind the charge result to the existing meter model at Wasm instruction cost.
The returned value exposes the Rust result of the charge. The meter's own
transition is specified by `bulkCharge`. -/
private def chargeBoundary (schedule : Schedule) (meter : Meter)
    (wrap : MeterError → HostError) : Budget := {
  charge := fun kind count input =>
    if kind = 0#i32 then
      .ok (encodeCharge wrap
        (bulkCharge schedule meter CostType.wasmInsnExec ⟨count.bv⟩
          (input.map fun word => ⟨word.bv⟩)).1)
    else .fail .undef
  available := .fail .undef
}

/-- Install the original Wasmi reader and reset. The error adapter is explicit,
and the settlement default uses only these two methods of the fuel trait. -/
private def storeOps {T : Type} (wrap : FuelError → HostError) : FuelRefillable (Store T) := {
  fuel_consumed := fun state => do
    let read ← Store.fuel_consumed state
    match read with
    | some value => .ok (.Ok value)
    | none => .ok (.Err (wrap .FuelMeteringDisabled))
  reset_fuel := fun state => do
    let (result, updated) ← Store.reset_fuel state
    .ok (wrapResult wrap result, updated)
  fuel_total := fun _ => .fail .undef
  add_fuel := fun _ _ => .fail .undef
  is_clean := fun _ => .fail .undef
  add_fuel_to_vm := fun _ _ => .fail .undef
  return_fuel_to_host := fun _ _ => .fail .undef
}

private theorem enabled_read {T : Type} (state : Store T) (wrap : FuelError → HostError)
    (enabled : meteringEnabled state) :
    (storeOps wrap).fuel_consumed state =
      .ok (.Ok (fromWord (budgetCounters state.inner.fuel).consumed)) := by
  change Aeneas.Std.bind (Store.fuel_consumed state) _ = _
  rw [NativeWasmiFuel.Bridge.store_fuel_consumed_matches, ite_eq_left enabled, bind_ok]
  rfl

private theorem disabled_read {T : Type} (state : Store T) (wrap : FuelError → HostError)
    (disabled : ¬ meteringEnabled state) :
    (storeOps wrap).fuel_consumed state = .ok (.Err (wrap .FuelMeteringDisabled)) := by
  change Aeneas.Std.bind (Store.fuel_consumed state) _ = _
  rw [NativeWasmiFuel.Bridge.store_fuel_consumed_matches, ite_eq_right disabled, bind_ok]

/-- Disabled metering propagates the mapped Wasmi reader error and retains the
entire store independently of the charge interface. -/
theorem disabled_metering_keeps_store {T : Type} (state : Store T)
    (wrap : FuelError → HostError) (budget : Budget) (disabled : ¬ meteringEnabled state) :
    FuelRefillable.return_fuel_to_host.default (storeOps wrap) state budget =
      .ok (.Err (wrap .FuelMeteringDisabled), state) := by
  exact Bridge.consumed_error_keeps_store _ _ _ _ (disabled_read state wrap disabled)

/-- With metering enabled, a charge error retains the store and a charge
success replaces only the two fuel counters. -/
theorem settlement_matches_store_effects {T : Type} (state : Store T)
    (schedule : Schedule) (meter : Meter) (wrapStore : FuelError → HostError)
    (wrapCharge : MeterError → HostError) (enabled : meteringEnabled state) :
    let charged := bulkCharge schedule meter CostType.wasmInsnExec
      (budgetCounters state.inner.fuel).consumed none
    FuelRefillable.return_fuel_to_host.default (storeOps wrapStore) state
      (chargeBoundary schedule meter wrapCharge) =
      .ok (match charged.1 with
        | .error error => (.Err (wrapCharge error), state)
        | .ok () => (.Ok (), withFuel state { remaining := 0#u64, total := 0#u64 })) := by
  let count := (budgetCounters state.inner.fuel).consumed
  have read := enabled_read state wrapStore enabled
  cases charge : bulkCharge schedule meter CostType.wasmInsnExec count none with
  | mk result next =>
    cases result with
    | error error =>
      have chargeError : (chargeBoundary schedule meter wrapCharge).charge
          0#i32 (fromWord count) none = .ok (.Err (wrapCharge error)) := by
        simpa [chargeBoundary, fromWord, UInt64.toBitVec, encodeCharge] using congrArg
          (fun value => Result.ok (encodeCharge wrapCharge value.1)) charge
      rw [Bridge.charge_error_keeps_store _ _ _ _ _ read chargeError]
    | ok success =>
      cases success
      have chargeOk : (chargeBoundary schedule meter wrapCharge).charge
          0#i32 (fromWord count) none = .ok (.Ok ()) := by
        simpa [chargeBoundary, fromWord, UInt64.toBitVec, encodeCharge] using congrArg
          (fun value => Result.ok (encodeCharge wrapCharge value.1)) charge
      rw [Bridge.successful_charge_resets_store _ _ _ _ read chargeOk]
      change Aeneas.Std.bind (Store.reset_fuel state) _ = _
      rw [NativeWasmiFuel.Bridge.store_reset_fuel_matches, ite_eq_left enabled, bind_ok]
      simp [wrapResult]

/-- The linked settlement agrees with the existing model on result and fuel. -/
theorem settlement_matches_meter_model {T : Type} (state : Store T)
    (schedule : Schedule) (meter : Meter) (wrapStore : FuelError → HostError)
    (wrapCharge : MeterError → HostError) (enabled : meteringEnabled state) :
    let predicted := settleWasmiFuel schedule meter (budgetCounters state.inner.fuel)
    Aeneas.Std.bind
      (FuelRefillable.return_fuel_to_host.default (storeOps wrapStore) state
        (chargeBoundary schedule meter wrapCharge))
      (fun (status, updated) => .ok (status, budgetCounters updated.inner.fuel)) =
    .ok (encodeCharge wrapCharge predicted.1, predicted.2.2) := by
  rw [settlement_matches_store_effects state schedule meter wrapStore wrapCharge enabled,
    bind_ok]
  unfold settleWasmiFuel
  cases h : bulkCharge schedule meter CostType.wasmInsnExec
    (budgetCounters state.inner.fuel).consumed none with
  | mk result next =>
    cases result with
    | error error => rfl
    | ok success =>
      cases success
      simp [withFuel, budgetCounters, encodeCharge]
      rfl

private def nativeError (error : NativeBudget.Code.host.error.HostError) : HostError :=
  ⟨error.error.1.val.toNat * 2^32 + error.error.2.val.toNat⟩

private def nativeBoundary (budget : BudgetImpl) : Budget := {
  charge := fun kind count input =>
    if kind = 0#i32 then
      Aeneas.Std.bind (BudgetImpl.charge budget ContractCostType.WasmInsnExec count input)
        (fun (status, _) => .ok (wrapResult nativeError status))
    else .fail .undef
  available := .fail .undef
}

/-- Settlement after successful access to the host budget. The state returned
by the native charge is retained even when the charge returns a Rust error. -/
def settleWithNativeBudget {T : Type} (state : Store T) (budget : BudgetImpl)
    (wrapStore : FuelError → HostError) :
    Result (core.result.Result Unit HostError × Store T × BudgetImpl) :=
  Aeneas.Std.bind ((storeOps wrapStore).fuel_consumed state) fun
  | .Err error => .ok (.Err error, state, budget)
  | .Ok count =>
    Aeneas.Std.bind (BudgetImpl.charge budget ContractCostType.WasmInsnExec count none)
      fun (status, nextBudget) =>
        match status with
        | .Err error => .ok (.Err (nativeError error), state, nextBudget)
        | .Ok () =>
          Aeneas.Std.bind ((storeOps wrapStore).reset_fuel state)
            (fun (result, nextStore) => .ok (result, nextStore, nextBudget))

/-- Projecting out the budget writeback recovers the original extracted Soroban
settlement, with the extracted budget charge supplying the charge result. -/
theorem settleWithNativeBudget_refines {T : Type} (state : Store T) (budget : BudgetImpl)
    (wrapStore : FuelError → HostError) :
    Aeneas.Std.bind (settleWithNativeBudget state budget wrapStore)
      (fun (status, nextStore, _) => .ok (status, nextStore)) =
    FuelRefillable.return_fuel_to_host.default (storeOps wrapStore) state
      (nativeBoundary budget) := by
  rw [Bridge.return_fuel_matches]
  unfold settleWithNativeBudget Bridge.settle
  rw [Aeneas.Std.bind_assoc]
  congr 1
  funext read
  cases read with
  | Err error => rw [bind_ok]
  | Ok count =>
    simp only [nativeBoundary, Aeneas.Std.bind_assoc]
    change _ = Aeneas.Std.bind (Aeneas.Std.bind
      (BudgetImpl.charge budget ContractCostType.WasmInsnExec count none) _) _
    simp only [Aeneas.Std.bind_assoc]
    congr 1
    funext charged
    rcases charged with ⟨status, nextBudget⟩
    cases status with
    | Err error => simp only [bind_ok, wrapResult]
    | Ok success =>
      cases success
      simp only [wrapResult, bind_ok, Aeneas.Std.bind_assoc]
      change Aeneas.Std.bind (Aeneas.Std.bind (Store.reset_fuel state) _) _ = _
      rw [Aeneas.Std.bind_assoc]
      congr 1
      funext reset
      rcases reset with ⟨status, nextStore⟩
      change Aeneas.Std.bind (.ok (wrapResult wrapStore status, nextStore)) _ = _
      rw [bind_ok]
      rfl

theorem settleWithNativeBudget_disabled {T : Type} (state : Store T) (budget : BudgetImpl)
    (wrapStore : FuelError → HostError) (disabled : ¬ meteringEnabled state) :
    settleWithNativeBudget state budget wrapStore =
      .ok (.Err (wrapStore .FuelMeteringDisabled), state, budget) := by
  rw [settleWithNativeBudget, disabled_read state wrapStore disabled, bind_ok]

/-- Both native resource charges and the Wasmi store update are observable.
The fuel counters reset on charge success and survive a charge rejection. -/
theorem settleWithNativeBudget_enabled {T : Type} (state : Store T) (budget : BudgetImpl)
    (wrapStore : FuelError → HostError) (enabled : meteringEnabled state) :
    let count := fromWord (budgetCounters state.inner.fuel).consumed
    let (status, nextBudget) :=
      NativeBudget.Bridge.implCharge budget ContractCostType.WasmInsnExec count none
    settleWithNativeBudget state budget wrapStore =
      .ok (match status with
        | .Err error => (.Err (nativeError error), state, nextBudget)
        | .Ok () => (.Ok (), withFuel state { remaining := 0#u64, total := 0#u64 }, nextBudget)) := by
  simp only [settleWithNativeBudget, enabled_read state wrapStore enabled, bind_ok,
    NativeBudget.Bridge.impl_charge_spec]
  cases charge : NativeBudget.Bridge.implCharge budget ContractCostType.WasmInsnExec
    (fromWord (budgetCounters state.inner.fuel).consumed) none with
  | mk status nextBudget =>
    cases status with
    | Err error => rfl
    | Ok success =>
      cases success
      change Aeneas.Std.bind (Aeneas.Std.bind (Store.reset_fuel state) _) _ = _
      rw [NativeWasmiFuel.Bridge.store_reset_fuel_matches, ite_eq_left enabled, bind_ok]
      change Aeneas.Std.bind (.ok (.Ok (), withFuel state { remaining := 0#u64, total := 0#u64 }) :
        Result (core.result.Result Unit HostError × Store T)) _ = _
      rw [bind_ok]

private def refCellBoundary (cell : Cell) : Budget := {
  charge := fun kind count input =>
    if kind = 0#i32 then
      Aeneas.Std.bind
        (NativeBudget.Code.budget.Budget.bulk_charge cell ContractCostType.WasmInsnExec count input)
        (fun status => .ok (wrapResult nativeError status))
    else .fail .undef
  available := .fail .undef
}

/-- The checked RefCell receipt supplies the charge result and budget state.
An accepted charge runs the extracted Wasmi reset. -/
def settleWithRefCell {T : Type} (state : Store T) (cell : Cell)
    (wrapStore : FuelError → HostError) :
    Result (core.result.Result Unit HostError × Store T × Cell) :=
  Aeneas.Std.bind ((storeOps wrapStore).fuel_consumed state) fun
  | .Err error => .ok (.Err error, state, cell)
  | .Ok count =>
    let receipt := NativeBudget.RefCellEffects.run cell ContractCostType.WasmInsnExec count none
    match receipt.result with
    | .Err error => .ok (.Err (nativeError error), state, receipt.cell)
    | .Ok () =>
      Aeneas.Std.bind ((storeOps wrapStore).reset_fuel state)
        (fun (result, nextStore) => .ok (result, nextStore, receipt.cell))

theorem settleWithRefCell_disabled {T : Type} (state : Store T) (cell : Cell)
    (wrapStore : FuelError → HostError) (disabled : ¬ meteringEnabled state) :
    settleWithRefCell state cell wrapStore =
      .ok (.Err (wrapStore .FuelMeteringDisabled), state, cell) := by
  rw [settleWithRefCell, disabled_read state wrapStore disabled, bind_ok]

theorem settleWithRefCell_enabled {T : Type} (state : Store T) (cell : Cell)
    (wrapStore : FuelError → HostError) (enabled : meteringEnabled state) :
    let count := fromWord (budgetCounters state.inner.fuel).consumed
    let receipt := NativeBudget.RefCellEffects.run cell ContractCostType.WasmInsnExec count none
    settleWithRefCell state cell wrapStore =
      .ok (match receipt.result with
        | .Err error => (.Err (nativeError error), state, receipt.cell)
        | .Ok () => (.Ok (), withFuel state { remaining := 0#u64, total := 0#u64 }, receipt.cell)) := by
  simp only [settleWithRefCell, enabled_read state wrapStore enabled, bind_ok]
  cases result : (NativeBudget.RefCellEffects.run cell ContractCostType.WasmInsnExec
    (fromWord (budgetCounters state.inner.fuel).consumed) none).result with
  | Err error => rfl
  | Ok success =>
    cases success
    change Aeneas.Std.bind (Aeneas.Std.bind (Store.reset_fuel state) _) _ = _
    rw [NativeWasmiFuel.Bridge.store_reset_fuel_matches, ite_eq_left enabled, bind_ok]
    change Aeneas.Std.bind (.ok (.Ok (), withFuel state { remaining := 0#u64, total := 0#u64 }) :
      Result (core.result.Result Unit HostError × Store T)) _ = _
    rw [bind_ok]

/-- The result and store projection agrees with the extracted settlement
default using the original extracted outer budget method. -/
theorem settleWithRefCell_refines {T : Type} (state : Store T) (cell : Cell)
    (wrapStore : FuelError → HostError) :
    Aeneas.Std.bind (settleWithRefCell state cell wrapStore)
      (fun (status, nextStore, _) => .ok (status, nextStore)) =
    FuelRefillable.return_fuel_to_host.default (storeOps wrapStore) state (refCellBoundary cell) := by
  by_cases enabled : meteringEnabled state
  · let count := fromWord (budgetCounters state.inner.fuel).consumed
    have measured : fromWord (budgetCounters state.inner.fuel).consumed = count := rfl
    have read := enabled_read state wrapStore enabled
    have charged : (refCellBoundary cell).charge 0#i32 count none =
        .ok (wrapResult nativeError (NativeBudget.RefCellEffects.run cell
          ContractCostType.WasmInsnExec count none).result) := by
      simp only [refCellBoundary, ite_true, NativeBudget.RefCellEffects.run_matches_native_result, bind_ok]
    cases result : (NativeBudget.RefCellEffects.run cell ContractCostType.WasmInsnExec count none).result with
    | Err error =>
      rw [result] at charged
      change (refCellBoundary cell).charge 0#i32 count none = .ok (.Err (nativeError error)) at charged
      rw [Bridge.charge_error_keeps_store _ _ _ _ _ read charged]
      simp only [settleWithRefCell_enabled _ _ _ enabled, measured, result, bind_ok]
    | Ok success =>
      cases success
      rw [result] at charged
      change (refCellBoundary cell).charge 0#i32 count none = .ok (.Ok ()) at charged
      rw [Bridge.successful_charge_resets_store _ _ _ _ read charged]
      simp only [settleWithRefCell_enabled _ _ _ enabled, measured, result, bind_ok]
      change _ = Aeneas.Std.bind (Store.reset_fuel state) _
      rw [NativeWasmiFuel.Bridge.store_reset_fuel_matches, ite_eq_left enabled, bind_ok]
      rfl
  · rw [settleWithRefCell_disabled _ _ _ enabled, bind_ok,
      disabled_metering_keeps_store _ _ _ enabled]

/-- Contention returns the borrow error with both inputs retained. -/
theorem settleWithRefCell_contended {T : Type} (state : Store T) (cell : Cell)
    (wrapStore : FuelError → HostError) (enabled : meteringEnabled state)
    (busy : cell.borrowCount ≠ 0) :
    let count := fromWord (budgetCounters state.inner.fuel).consumed
    let receipt := NativeBudget.RefCellEffects.run cell ContractCostType.WasmInsnExec count none
    receipt.beforeDrop = none ∧ settleWithRefCell state cell wrapStore =
      .ok (.Err (nativeError NativeBudget.Bridge.failedBorrow), state, cell) := by
  have contended := NativeBudget.RefCellEffects.contention_skips_charge_and_drop
    cell ContractCostType.WasmInsnExec (fromWord (budgetCounters state.inner.fuel).consumed) none busy
  constructor
  · rw [contended]
  · rw [settleWithRefCell_enabled state cell wrapStore enabled, contended]

/-- A rejected resource charge retains the written payload, restores the idle
borrow counter, and returns the original Wasmi store. -/
theorem settleWithRefCell_rejected {T : Type} (state : Store T) (cell : Cell)
    (wrapStore : FuelError → HostError) (enabled : meteringEnabled state) (free : cell.borrowCount = 0)
    (error : NativeBudget.Code.host.error.HostError)
    (rejected : (NativeBudget.RefCellEffects.run cell ContractCostType.WasmInsnExec
      (fromWord (budgetCounters state.inner.fuel).consumed) none).result = .Err error) :
    let count := fromWord (budgetCounters state.inner.fuel).consumed
    let receipt := NativeBudget.RefCellEffects.run cell ContractCostType.WasmInsnExec count none
    ∃ held, receipt.beforeDrop = some held ∧ held.borrowCount = -1 ∧
      BudgetImpl.charge cell.contents ContractCostType.WasmInsnExec count none =
        .ok (.Err error, held.contents) ∧
      receipt.cell.borrowCount = 0 ∧ receipt.cell.contents = held.contents ∧
      settleWithRefCell state cell wrapStore = .ok (.Err (nativeError error), state, receipt.cell) := by
  obtain ⟨held, before, active, charge, released, written⟩ :=
    NativeBudget.RefCellEffects.charge_writes_payload_before_guard_drop
      cell ContractCostType.WasmInsnExec (fromWord (budgetCounters state.inner.fuel).consumed) none free
  rw [rejected] at charge
  refine ⟨held, before, active, charge, released, written, ?_⟩
  rw [settleWithRefCell_enabled state cell wrapStore enabled, rejected]

end NativeFuelSettlement.Linked

#audit_soroban_theorem NativeFuelSettlement.Linked.disabled_metering_keeps_store
#audit_soroban_theorem NativeFuelSettlement.Linked.settlement_matches_store_effects
#audit_soroban_theorem NativeFuelSettlement.Linked.settlement_matches_meter_model
#audit_soroban_theorem NativeFuelSettlement.Linked.settleWithNativeBudget_refines
#audit_soroban_theorem NativeFuelSettlement.Linked.settleWithNativeBudget_disabled
#audit_soroban_theorem NativeFuelSettlement.Linked.settleWithNativeBudget_enabled
#audit_soroban_theorem NativeFuelSettlement.Linked.settleWithRefCell_refines
#audit_soroban_theorem NativeFuelSettlement.Linked.settleWithRefCell_disabled
#audit_soroban_theorem NativeFuelSettlement.Linked.settleWithRefCell_enabled
#audit_soroban_theorem NativeFuelSettlement.Linked.settleWithRefCell_contended
#audit_soroban_theorem NativeFuelSettlement.Linked.settleWithRefCell_rejected
