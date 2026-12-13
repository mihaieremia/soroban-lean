import ShadowExtract
import ShadowProof

namespace ShadowBudget
open BudgetWriteback Aeneas Aeneas.Std srbl_host30 ProductionMeter
open soroban_env_host.budget Extracted

theorem limit_calls (b : BudgetImpl) :
    checks b = .ok (if allowed b then .Ok () else .Err (7,5)) := by
  cases c : exceeded b.cpu_insns true <;> cases m : exceeded b.mem_bytes true <;>
    simp only [checks, ProductionMeter.limit, check, allowed, c, m, bind_ok] <;> rfl

theorem enter_correct (h : Heap) (p : Nat) :
    beginMode p h = .ok (enter p h) := by
  by_cases free : (h p).flag = 0
  · have locked : (setFlag h p (0 - 1) p).value = (h p).value := by simp [setFlag]
    cases c : exceeded (h p).value.cpu_insns true <;>
      cases m : exceeded (h p).value.mem_bytes true <;>
      simp only [beginMode, enter, free, ite_true, locked, limit_calls, bind_ok, mode,
        release h p _ free, allowed, c, m] <;> rfl
  · simp only [beginMode, enter, ite_eq_right free]

theorem leave_correct (h : Heap) (p : Nat) (prev : Bool) :
    endMode p prev h = leave p prev h := by
  by_cases free : (h p).flag = 0
  · have locked : (setFlag h p (0 - 1) p).value = (h p).value := by simp [setFlag]
    simp only [endMode, leave, free, ite_true, locked, mode, release h p _ free]
  · simp only [endMode, leave, ite_eq_right free]

theorem run_correct (h : Heap) (p : Nat) (f : Heap → Status × Heap) :
    Extracted.run p f h = .ok (shadow p (fun s => (f s).2) h) := by
  simp only [Extracted.run, enter_correct, shadow, bind_ok, leave_correct]
  rcases enter p h with ⟨_, _, _⟩; rfl

end ShadowBudget
#assert_module_standard_axioms
#emit_soroban_theorem_type ShadowBudget.limit_calls
#emit_soroban_theorem_type ShadowBudget.enter_correct
#emit_soroban_theorem_type ShadowBudget.leave_correct
#emit_soroban_theorem_type ShadowBudget.run_correct
