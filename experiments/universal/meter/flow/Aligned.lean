import Transfer

namespace ProductionFlow
open Aeneas Aeneas.Std srbl_host30 ProductionMeter
open soroban_env_host.budget soroban_wasmi.store
open soroban_env_host.vm.fuel_refillable

/-- The state witnesses are results of the mutable BudgetImpl calls. The
read-only Rc projection in the outer translation does not expose a store.
Consequently this theorem cannot identify the live post-RefCell state. -/
theorem reconcile (base : Methods) (b : BudgetImpl) (f : Fuel) :
    ∃ s q, b.charge .WasmInsnExec (used f) none = .ok (s,q) ∧
      match s with
      | .Err e =>
        FuelRefillable.return_fuel_to_host.default (methods base none) f ⟨b,true⟩ =
          .ok (.Err e, f) ∧
        before b f = .ok (.settlementError e, q, f)
      | .Ok _ =>
        FuelRefillable.return_fuel_to_host.default (methods base none) f ⟨b,true⟩ =
          .ok (.Ok (), zero) ∧
        ∃ t r, q.charge .DispatchHostFunction 1#u64 none = .ok (t,r) ∧
          Budget.charge ⟨q,true⟩ .DispatchHostFunction none = .ok t ∧
          before b f = .ok ((match t with
            | .Ok _ => Stage.enterGetter
            | .Err e => Stage.dispatchError e), r, zero) := by
  rw [charge_refines, before_refines]
  simp only [returned, refund, debit, ite_true, expected, used]
  cases charge b .WasmInsnExec (scalar (FuelCounter.consumed (counter f))) with
  | mk s q =>
    refine ⟨s,q,rfl,?_⟩
    cases s with
    | Err => exact ⟨rfl,rfl⟩
    | Ok =>
      refine ⟨rfl, ?_⟩
      simp only [charge_refines, single, debit, ite_true]
      cases charge q .DispatchHostFunction 1#u64 with
      | mk t r =>
        refine ⟨t,r,rfl,rfl,?_⟩
        cases t <;> rfl

theorem refill_aligned (base : Methods) (b : BudgetImpl) :
    ∃ fresh, after b = .ok (.Ok fresh) ∧
      FuelRefillable.add_fuel_to_vm.default (methods base none) zero ⟨b,true⟩ =
        .ok (.Ok (), fresh) ∧
      counter fresh = FuelCounter.fresh (budget b)
        (host (rate b.cpu_insns .WasmInsnExec).const_term) := by
  obtain ⟨out,h,eq⟩ := after_refines b
  refine ⟨out,h,?_,eq⟩
  rw [supplied]
  have same : out = ⟨price ⟨b,true⟩, price ⟨b,true⟩⟩ := by
    cases out with
    | mk r t =>
      simp only [counter, FuelCounter.fresh, FuelCounter.Counter.mk.injEq] at eq
      rw [show r = price ⟨b,true⟩ from congrArg scalar eq.1,
        show t = price ⟨b,true⟩ from congrArg scalar eq.2]
  rw [same]
  rfl
end ProductionFlow
#assert_module_standard_axioms
#emit_soroban_theorem_type ProductionFlow.reconcile
#emit_soroban_theorem_type ProductionFlow.refill_aligned
