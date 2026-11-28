import SorobanLean
import NativeFuelSettlement.Bridge
import NativeWasmiFuel.Bridge

namespace NativeFuelSettlement.Linked

open Aeneas.Std
open Code.vm.fuel_refillable (FuelRefillable)
open Code.host.error (HostError)
open Code.budget (Budget)
open NativeWasmiFuel.Code.store (Store FuelError)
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

/-- Disabled metering propagates the mapped Wasmi reader error and retains the
entire store independently of the charge interface. -/
theorem disabled_metering_keeps_store {T : Type} (state : Store T)
    (wrap : FuelError → HostError) (budget : Budget) (disabled : ¬ meteringEnabled state) :
    FuelRefillable.return_fuel_to_host.default (storeOps wrap) state budget =
      .ok (.Err (wrap .FuelMeteringDisabled), state) := by
  apply Bridge.consumed_error_keeps_store
  change Aeneas.Std.bind (Store.fuel_consumed state) _ = _
  rw [NativeWasmiFuel.Bridge.store_fuel_consumed_matches, ite_eq_right disabled, bind_ok]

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

end NativeFuelSettlement.Linked

#audit_soroban_theorem NativeFuelSettlement.Linked.disabled_metering_keeps_store
#audit_soroban_theorem NativeFuelSettlement.Linked.settlement_matches_store_effects
#audit_soroban_theorem NativeFuelSettlement.Linked.settlement_matches_meter_model
