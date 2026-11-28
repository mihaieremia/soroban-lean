import SorobanLean
import NativeBudget.Bridge
import NativeWasmiFuel.Bridge

namespace NativeWasmiFuel.Linked

open Aeneas.Std
open NativeBudget.Code.budget (BudgetImpl)
open NativeWasmiFuel.Code.store (Fuel)
open NativeWasmiFuel.Bridge (budgetCounters)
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

end NativeWasmiFuel.Linked

#audit_soroban_theorem NativeWasmiFuel.Linked.refill_from_pinned_budget
