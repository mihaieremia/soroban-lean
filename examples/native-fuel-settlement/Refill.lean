import SorobanLean
import NativeFuelSettlement.Bridge
import NativeWasmiFuel.Bridge
import NativeBudget.RefCellEffects

namespace NativeFuelSettlement.Refill

open Aeneas.Std
open Code.budget (Budget)
open Code.host.error (HostError)
open Code.vm.fuel_refillable (FuelRefillable)
open NativeBudget.RefCellEffects (Cell readFuel readFuel_matches_native_and_preserves_cell)
open NativeWasmiFuel.Code.func.caller (Caller)
open NativeWasmiFuel.Code.store (FuelError)
open NativeWasmiFuel.Bridge (budgetCounters fromWord meteringEnabled withCallerStore withFuel)
open SorobanLean.Host.Budget

private theorem fromWord_eq_zero (word : UInt64) : fromWord word = 0#u64 ↔ word = 0 := by
  constructor
  · intro equal
    exact congrArg (fun value : U64 => (⟨value.bv⟩ : UInt64)) equal
  · rintro rfl
    rfl

private def optionFuel (disabled : HostError) : Option U64 → core.result.Result U64 HostError
  | none => .Err disabled
  | some value => .Ok value

private def withReaders {T : Type} (wrap : FuelError → HostError) : FuelRefillable (Caller T) where
  fuel_consumed := fun state => do
    let value ← Caller.fuel_consumed state
    .ok (optionFuel (wrap .FuelMeteringDisabled) value)
  fuel_total := fun state => do
    let value ← Caller.fuel_total state
    .ok (optionFuel (wrap .FuelMeteringDisabled) value)
  add_fuel := fun state amount => do
    let (status, updated, _) ← Caller.add_fuel state amount
    .ok (match status with
      | .Ok () => (.Ok (), updated)
      | .Err error => (.Err (wrap error), updated))
  reset_fuel := fun _ => .fail .undef
  is_clean := fun _ => .fail .undef
  add_fuel_to_vm := fun _ _ => .fail .undef
  return_fuel_to_host := fun _ _ => .fail .undef

private def callerOps {T : Type} (wrap : FuelError → HostError) : FuelRefillable (Caller T) :=
  { withReaders wrap with is_clean := FuelRefillable.is_clean.default (withReaders wrap) }

private def supplied (available : Result (core.result.Result U64 HostError)) : Budget :=
  { charge := fun _ _ _ => .fail .undef, available }

private def counters {T : Type} (caller : Caller T) : VmFuel :=
  budgetCounters caller.ctx.store.inner.fuel

private theorem clean_iff (fuel : VmFuel) : fuel = {} ↔ fuel.consumed = 0 ∧ fuel.total = 0 := by
  cases fuel
  simp

/-- Both counters must be zero. The original Rust method reads the consumed
counter first and returns its error without attempting the total read. -/
theorem caller_cleanliness {T : Type} (caller : Caller T) (wrap : FuelError → HostError) :
    (callerOps wrap).is_clean caller =
      .ok (if meteringEnabled caller.ctx.store then .Ok (decide (counters caller = {}))
        else .Err (wrap .FuelMeteringDisabled)) := by
  have counterProjection : budgetCounters caller.ctx.store.inner.fuel = counters caller := rfl
  simp only [callerOps, FuelRefillable.is_clean.default, withReaders,
    NativeWasmiFuel.Bridge.caller_fuel_consumed_matches,
    NativeWasmiFuel.Bridge.caller_fuel_total_matches,
    NativeWasmiFuel.Bridge.store_fuel_consumed_matches,
    NativeWasmiFuel.Bridge.store_fuel_total_matches, counterProjection]
  by_cases enabled : meteringEnabled caller.ctx.store
  · by_cases consumed : (counters caller).consumed = 0 <;>
      by_cases total : (counters caller).total = 0 <;>
        simp [enabled, consumed, total, optionFuel, bind_ok, fromWord_eq_zero, clean_iff,
          core.result.Result.Insts.CoreOpsTry.branch]
  · simp [enabled, optionFuel, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

private def dirtyError : HostError := ⟨2^32 + 7⟩

private def filled {T : Type} (caller : Caller T) (amount : U64) : Caller T :=
  withCallerStore caller (withFuel caller.ctx.store { remaining := amount, total := amount })

private theorem add_clean {T : Type} (caller : Caller T) (wrap : FuelError → HostError)
    (amount : U64) (enabled : meteringEnabled caller.ctx.store) (clean : counters caller = {}) :
    (callerOps wrap).add_fuel caller amount = .ok (.Ok (), filled caller amount) := by
  change Aeneas.Std.bind (Caller.add_fuel caller amount) _ = _
  rw [NativeWasmiFuel.Bridge.caller_add_fuel_matches,
    NativeWasmiFuel.Bridge.store_add_fuel_matches, ite_eq_left enabled,
    NativeWasmiFuel.Bridge.add_fuel_clean_counter _ amount clean]
  simp [filled]

/-- Covers both counter failures, the budget-result branches, and the complete
caller returned by the original Wasmi addition. -/
theorem caller_refill {T : Type} (caller : Caller T) (wrap : FuelError → HostError)
    (available : Result (core.result.Result U64 HostError)) :
    FuelRefillable.add_fuel_to_vm.default (callerOps wrap) caller (supplied available) =
      if meteringEnabled caller.ctx.store then
        if counters caller = {} then
          Aeneas.Std.bind available fun
            | .Ok amount => .ok (.Ok (), filled caller amount)
            | .Err error => .ok (.Err error, caller)
        else .ok (.Err dirtyError, caller)
      else .ok (.Err (wrap .FuelMeteringDisabled), caller) := by
  rw [FuelRefillable.add_fuel_to_vm.default, caller_cleanliness]
  by_cases enabled : meteringEnabled caller.ctx.store
  · by_cases clean : counters caller = {}
    · simp [enabled, clean,
        core.result.Result.Insts.CoreOpsTry.branch,
        Code.host.Host.Insts.Soroban_env_hostBudgetAsBudget.as_budget,
        Code.budget.Budget.get_wasmi_fuel_remaining, supplied]
      apply congrArg (Aeneas.Std.bind available)
      funext result
      cases result with
      | Ok amount =>
        simp only [bind_ok, add_clean caller wrap amount enabled clean]
      | Err error =>
        simp [bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · simp [enabled, clean, core.result.Result.Insts.CoreOpsTry.branch]
      simp only [Aeneas.Std.lift, bind_ok, Code.host.error.Host.err]
      rfl
  · simp [enabled, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

private def budgetError (error : NativeBudget.Code.host.error.HostError) : HostError :=
  ⟨error.error.1.val.toNat * 2^32 + error.error.2.val.toNat⟩

private def budgetSupply (cell : Cell) :
    Result (core.result.Result U64 HostError) := do
  let (result, _) ← readFuel cell
  .ok (match result with | .Ok amount => .Ok amount | .Err error => .Err (budgetError error))

/-- When the counters are clean, budget contention propagates the native
borrow error and leaves the caller unchanged. -/
theorem caller_refill_contended {T : Type} (caller : Caller T) (wrap : FuelError → HostError)
    (cell : Cell) (busy : cell.borrowCount ≠ 0) (enabled : meteringEnabled caller.ctx.store)
    (clean : counters caller = {}) :
    FuelRefillable.add_fuel_to_vm.default (callerOps wrap) caller (supplied (budgetSupply cell)) =
      .ok (.Err (budgetError NativeBudget.Bridge.failedBorrow), caller) := by
  rw [caller_refill, ite_eq_left enabled, ite_eq_left clean, budgetSupply,
    readFuel_matches_native_and_preserves_cell, NativeBudget.Bridge.outer_fuel_result_projection,
    ite_eq_right busy]
  simp

private def observeRefill {T : Type} (result : core.result.Result Unit HostError × Caller T) :
    Except Unit VmFuel :=
  match result.1 with
  | .Ok () => .ok (counters result.2)
  | .Err _ => .error ()

private theorem counters_filled {T : Type} (caller : Caller T) (amount : UInt64) :
    counters (filled caller (fromWord amount)) = { total := amount } := by
  change ({ consumed := amount - amount, total := amount } : VmFuel) = _
  simp

/-- With the native budget's limit, usage and rate related to the Lean meter,
the dispatcher's refill has the same success/failure and final fuel projection.
The caller theorem above also distinguishes the exact dirty-counter error. -/
theorem caller_refill_matches_meter {T : Type} (caller : Caller T) (wrap : FuelError → HostError)
    (cell : Cell) (idle : cell.borrowCount = 0)
    (schedule : Schedule) (meter : Meter)
    (limit : meter.normal.cpu.limit = ⟨cell.contents.cpu_insns.limit.bv⟩)
    (usage : meter.normal.cpu.consumed = ⟨cell.contents.cpu_insns.net_count.bv⟩)
    (rate : (schedule.cpu CostType.wasmInsnExec).constant =
      ⟨(NativeBudget.Bridge.wasmInsnCost cell.contents.cpu_insns).const_term.bv⟩)
    (enabled : meteringEnabled caller.ctx.store) :
    Aeneas.Std.bind (FuelRefillable.add_fuel_to_vm.default (callerOps wrap) caller
      (supplied (budgetSupply cell))) (fun result => .ok (observeRefill result)) =
        .ok (refillWasmiFuel schedule meter (counters caller)) := by
  rw [caller_refill, ite_eq_left enabled, budgetSupply,
    readFuel_matches_native_and_preserves_cell, NativeBudget.Bridge.outer_fuel_result_projection,
    ite_eq_left idle,
    NativeBudget.Bridge.available_wasmi_fuel_matches_host cell.contents schedule meter limit usage rate,
    refillWasmiFuel]
  by_cases clean : counters caller = {}
  · have zeros := (clean_iff _).mp clean
    simp [ite_eq_left clean, ite_eq_left zeros, observeRefill]
    exact counters_filled caller (availableWasmiFuel schedule meter)
  · have dirty : ¬((counters caller).consumed = 0 ∧ (counters caller).total = 0) :=
      fun zero => clean ((clean_iff _).mpr zero)
    simp only [ite_eq_right clean, ite_eq_right dirty, bind_ok, observeRefill]

end NativeFuelSettlement.Refill

#audit_soroban_theorem NativeFuelSettlement.Refill.caller_cleanliness
#audit_soroban_theorem NativeFuelSettlement.Refill.caller_refill
#audit_soroban_theorem NativeFuelSettlement.Refill.caller_refill_contended
#audit_soroban_theorem NativeFuelSettlement.Refill.caller_refill_matches_meter
