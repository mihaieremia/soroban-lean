import LiveFlow

namespace BudgetWriteback
open Aeneas Aeneas.Std srbl_host30 ProductionMeter
set_option maxHeartbeats 4000000
open soroban_env_host.budget
open stellar_xdr.generated.contract_cost_type

theorem counter_safe :
    (0#64 - 1).toInt = -1 ∧ ((0#64 - 1) + 1).toInt = 0 ∧
    -(2 ^ 63 : Int) ≤ (0#64).toInt - 1 ∧ (0#64 - 1).toInt + 1 < 2 ^ 63 := by
  decide

theorem release (h : Heap) (p : Nat) (v : BudgetImpl) (free : (h p).flag = 0) :
    setFlag (setValue (setFlag h p (0 - 1)) p v) p ((0 - 1) + 1) =
      setValue h p v := by
  funext i
  by_cases same : i = p
  · subst i; simp [setFlag, setValue, free]
  · simp [setFlag, setValue, same]

theorem bulk_correct (h : Heap) (p : Nat) (ty : ContractCostType) (n : U64) :
    bulk h p ty n = .ok (step h p ty n) := by
  have locked : (setFlag h p (0 - 1) p).value = (h p).value := by simp [setFlag]
  by_cases free : (h p).flag = 0
  · simp only [bulk, step, free, ite_true, locked, charge_refines, Aeneas.Std.uncurry,
      bind_ok, release h p _ free]
  · simp only [bulk, step, ite_eq_right free]

theorem single_correct (h : Heap) (p : Nat) (ty : ContractCostType) :
    single h p ty = .ok (step h p ty 1#u64) := bulk_correct h p ty 1#u64

theorem status (h : Heap) (p : Nat) (ty : ContractCostType) (n : U64) :
    (project h p).bulk_charge ty n none = .ok (step h p ty n).1 ∧
    (project h p).charge ty none = .ok (step h p ty 1#u64).1 := by
  rw [ProductionFlow.bulk, ProductionFlow.single]
  by_cases free : (h p).flag = 0#64 <;> simp [project, step, free, ProductionFlow.debit]

/-- Every alias sees the new payload, even when the charge returned an error.
Every counter is restored and other allocations are unchanged. -/
theorem observe (h : Heap) (p q : Nat) (ty : ContractCostType) (n : U64) :
    ((step h p ty n).2 q).flag = (h q).flag ∧
    ((step h p ty n).2 q).value =
      if q = p ∧ (h p).flag = 0 then (ProductionMeter.charge (h p).value ty n).2
      else (h q).value := by
  by_cases same : q = p <;> by_cases free : (h p).flag = 0#64 <;> simp [step, same, free, setValue]

theorem retained (h : Heap) (p : Nat) (ty : ContractCostType) (n : U64)
    (e : Nat × Nat) (v : BudgetImpl) (free : (h p).flag = 0)
    (failed : (h p).value.charge ty n none = .ok (.Err e, v)) :
    bulk h p ty n = .ok (.Err e, setValue h p v) := by
  rw [charge_refines, Result.ok.injEq] at failed
  rw [bulk_correct]
  simp only [step, ite_eq_left free, failed]

open soroban_wasmi.store

/-- Enabled-store prefix with both debit calls sharing an allocation. -/
def runPrefix (h : Heap) (p : Nat) (f : Fuel) : Result (Stage × Heap × Fuel) := do
  let used ← f.fuel_consumed
  let (s,q) ← bulk h p .WasmInsnExec used
  match s with
  | .Err e => Result.ok (.settlementError e, q, f)
  | .Ok _ =>
    let empty ← f.reset_fuel
    let (t,r) ← single q p .DispatchHostFunction
    match t with
    | .Err e => Result.ok (.dispatchError e, r, empty)
    | .Ok _ => Result.ok (.enterGetter, r, empty)

private theorem overwrite (h : Heap) (p : Nat) (first last : BudgetImpl) :
    setValue (setValue h p first) p last = setValue h p last := by
  funext i
  by_cases same : i = p <;> simp [same, setValue]

theorem prefix_correct (h : Heap) (p : Nat) (f : Fuel) :
    runPrefix h p f =
      if (h p).flag = 0 then
        (do
          let (stage, value, fuel) ← ProductionMeter.before (h p).value f
          Result.ok (stage, setValue h p value, fuel))
      else .ok (.settlementError ProductionFlow.conflict, h, f) := by
  have here (v : BudgetImpl) : (setValue h p v p).flag = (h p).flag ∧
      (setValue h p v p).value = v := by simp [setValue]
  by_cases free : (h p).flag = 0
  · simp only [runPrefix, consumed, bulk_correct, single_correct, step, free, ite_true,
      (reset f).1, Aeneas.Std.uncurry, bind_ok, before_refines, expected]
    cases charge (h p).value .WasmInsnExec
        (scalar (FuelCounter.consumed (counter f))) with
    | mk s q =>
      cases s with
      | Err => rfl
      | Ok =>
        simp only [(here q).1, free, ite_true, (here q).2, overwrite]
        cases charge q .DispatchHostFunction 1#u64 with
        | mk t r => cases t <;> rfl
  · simp only [runPrefix, consumed, bulk_correct, step, ite_eq_right free, bind_ok, Aeneas.Std.uncurry]

end BudgetWriteback
#assert_module_standard_axioms
#emit_soroban_theorem_type BudgetWriteback.counter_safe
#emit_soroban_theorem_type BudgetWriteback.release
#emit_soroban_theorem_type BudgetWriteback.bulk_correct
#emit_soroban_theorem_type BudgetWriteback.single_correct
#emit_soroban_theorem_type BudgetWriteback.status
#emit_soroban_theorem_type BudgetWriteback.observe
#emit_soroban_theorem_type BudgetWriteback.retained
#emit_soroban_theorem_type BudgetWriteback.prefix_correct
