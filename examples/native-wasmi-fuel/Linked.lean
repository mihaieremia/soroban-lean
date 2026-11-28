import SorobanLean
import NativeBudget.Bridge
import NativeWasmiFuel.Bridge

namespace NativeWasmiFuel.Linked

open Aeneas.Std
open NativeBudget.Code.budget (BudgetImpl)
open NativeWasmiFuel.Code.store (Fuel Store FuelError)
open NativeWasmiFuel.Bridge (budgetCounters fromWord meteringEnabled observeFuelCharge withFuel)
open SorobanLean.Host.Budget

/-- The production budget supplies the same fuel as the Lean model, and its
amount refills both counters in the production Wasmi counter method. -/
theorem refill_from_pinned_budget (budget : BudgetImpl) (counter : Fuel)
    (schedule : Schedule) (meter : Meter)
    (limit : meter.normal.cpu.limit = ⟨budget.cpu_insns.limit.bv⟩)
    (usage : meter.normal.cpu.consumed = ⟨budget.cpu_insns.net_count.bv⟩)
    (rate : (schedule.cpu CostType.wasmInsnExec).constant =
      ⟨(NativeBudget.Bridge.wasmInsnCost budget.cpu_insns).const_term.bv⟩)
    (clean : budgetCounters counter = {}) :
    (do
      let result ← BudgetImpl.get_wasmi_fuel_remaining budget
      match result with
      | .Ok delta =>
        let counter ← Fuel.add_fuel counter delta
        Result.ok (core.result.Result.Ok counter)
      | .Err error => Result.ok (core.result.Result.Err error)) =
      Result.ok (.Ok {
        remaining := ⟨(availableWasmiFuel schedule meter).toBitVec⟩,
        total := ⟨(availableWasmiFuel schedule meter).toBitVec⟩ }) := by
  rw [NativeBudget.Bridge.available_wasmi_fuel_matches_host budget schedule meter limit usage rate,
    bind_ok]
  let amount : U64 := ⟨(availableWasmiFuel schedule meter).toBitVec⟩
  have refill : Fuel.add_fuel counter amount = .ok { remaining := amount, total := amount } :=
    NativeWasmiFuel.Bridge.refill_clean_counter counter schedule meter clean
  change Aeneas.Std.bind (Fuel.add_fuel counter amount)
    (fun updated => Result.ok (core.result.Result.Ok updated)) = _
  rw [refill, bind_ok]

/-- A clean, metered Wasmi store accepts the amount computed from the
production budget and preserves the rest of the store. -/
theorem refill_store_from_pinned_budget {T : Type} (budget : BudgetImpl) (state : Store T)
    (schedule : Schedule) (meter : Meter)
    (limit : meter.normal.cpu.limit = ⟨budget.cpu_insns.limit.bv⟩)
    (usage : meter.normal.cpu.consumed = ⟨budget.cpu_insns.net_count.bv⟩)
    (rate : (schedule.cpu CostType.wasmInsnExec).constant =
      ⟨(NativeBudget.Bridge.wasmInsnCost budget.cpu_insns).const_term.bv⟩)
    (enabled : meteringEnabled state)
    (clean : budgetCounters state.inner.fuel = {}) :
    (do
      let result ← BudgetImpl.get_wasmi_fuel_remaining budget
      match result with
      | .Ok delta =>
        let updated ← Store.add_fuel state delta
        Result.ok (core.result.Result.Ok updated)
      | .Err error => Result.ok (core.result.Result.Err error)) =
      Result.ok (.Ok (.Ok (), withFuel state {
        remaining := ⟨(availableWasmiFuel schedule meter).toBitVec⟩,
        total := ⟨(availableWasmiFuel schedule meter).toBitVec⟩ })) := by
  rw [NativeBudget.Bridge.available_wasmi_fuel_matches_host budget schedule meter limit usage rate,
    bind_ok]
  let amount : U64 := ⟨(availableWasmiFuel schedule meter).toBitVec⟩
  have refill : Fuel.add_fuel state.inner.fuel amount = .ok {
      remaining := amount, total := amount } :=
    NativeWasmiFuel.Bridge.refill_clean_counter state.inner.fuel schedule meter clean
  change Aeneas.Std.bind (Store.add_fuel state amount)
    (fun updated => Result.ok (core.result.Result.Ok updated)) = _
  rw [NativeWasmiFuel.Bridge.store_add_fuel_matches, ite_eq_left enabled,
    refill, bind_ok, bind_ok]


/-- Use the amount from the native budget to fill a clean counter, then
charge the first Wasmi block. This also covers zero fuel and the exact
boundary where all supplied fuel is consumed. -/
theorem charge_refilled_counter (budget : BudgetImpl) (counter : Fuel) (charge : UInt64)
    (clean : budgetCounters counter = {}) :
    let schedule := NativeBudget.Bridge.schedule budget
    let meter := NativeBudget.Bridge.meter budget
    let supplied := availableWasmiFuel schedule meter
    Aeneas.Std.bind (BudgetImpl.get_wasmi_fuel_remaining budget) (fun result =>
        match result with
        | .Err _ => .fail .undef
        | .Ok delta => Aeneas.Std.bind (Fuel.add_fuel counter delta) (fun filled =>
            observeFuelCharge filled (fromWord charge))) =
      .ok (consumeWasmiFuel { total := supplied } charge) := by
  let schedule := NativeBudget.Bridge.schedule budget
  let meter := NativeBudget.Bridge.meter budget
  have rate : (schedule.cpu CostType.wasmInsnExec).constant =
      ⟨(NativeBudget.Bridge.wasmInsnCost budget.cpu_insns).const_term.bv⟩ := by
    rw [← NativeBudget.Bridge.costType_wasmInsnExec]
    rfl
  have quote := NativeBudget.Bridge.available_wasmi_fuel_matches_host budget schedule meter rfl rfl rate
  change _ = Result.ok (consumeWasmiFuel { total := availableWasmiFuel schedule meter } charge)
  rw [quote, bind_ok]
  let amount := fromWord (availableWasmiFuel schedule meter)
  change Aeneas.Std.bind (Fuel.add_fuel counter amount) _ = _
  rw [NativeWasmiFuel.Bridge.add_fuel_clean_counter counter amount clean, bind_ok,
      NativeWasmiFuel.Bridge.consume_fuel_projects]
  have fill : budgetCounters { remaining := amount, total := amount } =
      { total := availableWasmiFuel schedule meter } := by
    change ({ consumed := availableWasmiFuel schedule meter - availableWasmiFuel schedule meter,
              total := availableWasmiFuel schedule meter } : VmFuel) = _
    simp
  rw [fill]
  rfl

end NativeWasmiFuel.Linked

#audit_soroban_theorem NativeWasmiFuel.Linked.refill_from_pinned_budget

#audit_soroban_theorem NativeWasmiFuel.Linked.refill_store_from_pinned_budget

#audit_soroban_theorem NativeWasmiFuel.Linked.charge_refilled_counter
