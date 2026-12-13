import ShadowFlow

namespace ShadowBudget
open BudgetWriteback Aeneas Aeneas.Std srbl_host30 ProductionMeter
open soroban_env_host.budget stellar_xdr.generated.contract_cost_type
set_option maxHeartbeats 3000000

theorem failed_entry (h : Heap) (p : Nat) (f : Heap → Heap) (busy : (h p).flag ≠ 0) :
    enter p h = (false, false, h) ∧ shadow p f h = h := by
  simp only [shadow, enter, leave, ite_eq_right busy, Bool.false_eq_true, ite_false, and_self]

theorem failed_exit (h : Heap) (p : Nat) (prev : Bool) (busy : (h p).flag ≠ 0) :
    leave p prev h = h := by simp only [leave, ite_eq_right busy]

theorem mode_restore (h : Heap) (p : Nat) (v : Bool) :
    mode (mode h p v) p (h p).value.is_in_shadow_mode = h := by
  funext i
  by_cases same : i = p <;> simp [same, mode, setValue]

theorem skipped (h : Heap) (p : Nat) (f : Heap → Heap) (over : allowed (h p).value = false) :
    shadow p f h = h := by
  by_cases free : (h p).flag = 0
  · have eq : (mode h p true p).flag = 0 := by simp [mode, setValue, free]
    simp only [shadow, enter, free, over, ite_true, Bool.false_eq_true, ite_false, leave, eq,
      mode_restore]
  · exact (failed_entry h p f free).2

theorem started (h : Heap) (p : Nat) (f : Heap → Heap) (free : (h p).flag = 0)
    (under : allowed (h p).value = true) :
    shadow p f h = leave p (h p).value.is_in_shadow_mode (f (mode h p true)) := by
  simp [shadow, enter, free, under]

theorem nested (h : Heap) (p : Nat) (f : Heap → Heap) (free : (h p).flag = 0)
    (under : allowed (h p).value = true) (released : (f (mode h p true) p).flag = 0) :
    let inner := shadow p f (mode h p true)
    (inner p).value.is_in_shadow_mode = true ∧
    shadow p (shadow p f) h = shadow p f h := by
  have lock : (mode h p true p).flag = 0 := by simp [mode, setValue, free]
  have ok : allowed (mode h p true p).value = true := by
    simpa [mode, setValue, allowed] using under
  have on_ : (mode h p true p).value.is_in_shadow_mode = true := by simp [mode, setValue]
  have twice : ∀ s : Heap, ∀ b : Bool, mode (mode s p true) p b = mode s p b := by
    intro s b
    funext i
    by_cases same : i = p <;> simp [mode, setValue, same]
  have again : ∀ s : Heap, (mode s p true p).flag = (s p).flag := by
    intro s; simp [mode, setValue]
  have done : ∀ s : Heap, (mode s p true p).value.is_in_shadow_mode = true := by
    intro s; simp [mode, setValue]
  simp only [started h p _ free under, started _ p f lock ok, twice, on_, leave, released,
    ite_true, done, again, and_self]

/-- All host budget fields except the mode bit and the two shadow counters. -/
def resources (b : BudgetImpl) :=
  ({b.cpu_insns with shadow_net_count := 0#u64}, {b.mem_bytes with shadow_net_count := 0#u64},
   b.tracker.cost_trackers.val, b.tracker.meter_count, b.tracker.time_tracker,
   b.fuel_costs, b.depth_limit)

theorem charge_resources (b : BudgetImpl) (ty : ContractCostType) (n : U64)
    (active : b.is_in_shadow_mode = true) :
    resources (charge b ty n).2 = resources b := by
  have same : (write b ty (tracker b ty)).cost_trackers.val = b.tracker.cost_trackers.val := by
    rw [write_eq]
    simp [tracker]
  simp only [charge, active, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]
  split <;> simp only [resources, post, ite_true, same] <;> simp [write, active]

end ShadowBudget
#assert_module_standard_axioms
#emit_soroban_theorem_type ShadowBudget.failed_entry
#emit_soroban_theorem_type ShadowBudget.failed_exit
#emit_soroban_theorem_type ShadowBudget.mode_restore
#emit_soroban_theorem_type ShadowBudget.skipped
#emit_soroban_theorem_type ShadowBudget.started
#emit_soroban_theorem_type ShadowBudget.nested
#emit_soroban_theorem_type ShadowBudget.charge_resources
