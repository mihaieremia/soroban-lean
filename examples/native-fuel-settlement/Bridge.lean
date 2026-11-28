import NativeFuelSettlement.Code.Funs

namespace NativeFuelSettlement.Bridge

open Aeneas Aeneas.Std
open Code.vm.fuel_refillable (FuelRefillable)
open Code.host.error (HostError)
open Code.budget (Budget)

/-- The settlement interface reads the consumed counter and charges Wasm
instructions with no input before attempting the reset. -/
def settle {Store : Type _} (ops : FuelRefillable Store) (state : Store) (budget : Budget) :
    Result (core.result.Result Unit HostError × Store) := do
  let consumed ← ops.fuel_consumed state
  match consumed with
  | .Err error => .ok (.Err error, state)
  | .Ok fuel =>
    let charged ← budget.charge 0#i32 fuel none
    match charged with
    | .Err error => .ok (.Err error, state)
    | .Ok () => ops.reset_fuel state

/-- The translated default method agrees with settlement for all implementations
of the counter, charge, and reset operations. -/
theorem return_fuel_matches {Store : Type _} (ops : FuelRefillable Store)
    (state : Store) (budget : Budget) :
    FuelRefillable.return_fuel_to_host.default ops state budget = settle ops state budget := by
  unfold FuelRefillable.return_fuel_to_host.default settle
  congr 1
  funext consumed
  cases consumed with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok fuel =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      Code.host.Host.Insts.Soroban_env_hostBudgetAsBudget.as_budget,
      Code.budget.Budget.bulk_charge]
    congr 1
    funext charged
    cases charged with
    | Err error =>
      simp [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | Ok success =>
      cases success
      simp [bind_ok]

theorem consumed_error_keeps_store {Store : Type _} (ops : FuelRefillable Store)
    (state : Store) (budget : Budget) (error : HostError)
    (read : ops.fuel_consumed state = .ok (.Err error)) :
    FuelRefillable.return_fuel_to_host.default ops state budget = .ok (.Err error, state) := by
  rw [return_fuel_matches, settle, read, bind_ok]

theorem charge_error_keeps_store {Store : Type _} (ops : FuelRefillable Store)
    (state : Store) (budget : Budget) (fuel : U64) (error : HostError)
    (read : ops.fuel_consumed state = .ok (.Ok fuel))
    (charge : budget.charge 0#i32 fuel none = .ok (.Err error)) :
    FuelRefillable.return_fuel_to_host.default ops state budget = .ok (.Err error, state) := by
  rw [return_fuel_matches, settle, read, bind_ok]
  change Aeneas.Std.bind (budget.charge 0#i32 fuel none) _ = _
  rw [charge, bind_ok]

theorem successful_charge_resets_store {Store : Type _} (ops : FuelRefillable Store)
    (state : Store) (budget : Budget) (fuel : U64)
    (read : ops.fuel_consumed state = .ok (.Ok fuel))
    (charge : budget.charge 0#i32 fuel none = .ok (.Ok ())) :
    FuelRefillable.return_fuel_to_host.default ops state budget = ops.reset_fuel state := by
  rw [return_fuel_matches, settle, read, bind_ok]
  change Aeneas.Std.bind (budget.charge 0#i32 fuel none) _ = _
  rw [charge, bind_ok]

end NativeFuelSettlement.Bridge
