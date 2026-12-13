import ProofBoundary

namespace ProductionMeter
open Aeneas Aeneas.Std srbl_host30 SorobanLean.Host
open soroban_env_host.budget dimension soroban_wasmi.store
open stellar_xdr.generated.contract_cost_type

set_option maxHeartbeats 3000000

private theorem update_eq (xs : List CostTracker) (i : Nat) (t : CostTracker) :
    xs.set_opt i (some t) = xs.set i t := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => simp [List.set_opt, ih]

theorem write_eq (b : BudgetImpl) (ty : ContractCostType) (t : CostTracker) :
    (write b ty t).cost_trackers.val =
      b.tracker.cost_trackers.val.set (index ty).val t := by
  unfold write
  simp [Slice.set_opt_val_eq, update_eq]

theorem written (b : BudgetImpl) (ty : ContractCostType) (t : CostTracker) (j : Nat) :
    (write b ty t).cost_trackers.val[j]? =
      if j = (index ty).val then some t else b.tracker.cost_trackers.val[j]? := by
  rw [write_eq]
  by_cases h : j = (index ty).val
  · rw [ite_eq_left h, h]
    apply List.getElem?_set_self
    have length : b.tracker.cost_trackers.val.length = 95 := by simp
    rw [length]; exact index_lt ty
  · rw [ite_eq_right h, List.getElem?_set_ne (Ne.symm h)]

theorem frame (b : BudgetImpl) (ty : ContractCostType) (n : U64) :
    let q := (charge b ty n).2
    q.depth_limit = b.depth_limit ∧ q.fuel_costs = b.fuel_costs ∧
    q.tracker.time_tracker = b.tracker.time_tracker ∧
    q.is_in_shadow_mode = b.is_in_shadow_mode ∧
    q.cpu_insns.cost_models = b.cpu_insns.cost_models ∧
    q.mem_bytes.cost_models = b.mem_bytes.cost_models ∧
    ∀ j, j ≠ (index ty).val → q.tracker.cost_trackers.val[j]? = b.tracker.cost_trackers.val[j]? := by
  cases sh : b.is_in_shadow_mode <;>
    simp only [charge, sh, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
  all_goals repeat' split
  all_goals simp only [written, post, Bool.false_eq_true, ↓reduceIte, true_and]
  all_goals refine ⟨rfl, ?_⟩
  all_goals intro j hj; rw [ite_eq_right hj]

theorem dispatch_stable (b : BudgetImpl) (n : U64) :
    request (charge b .WasmInsnExec n).2 .DispatchHostFunction 1#u64 =
      request b .DispatchHostFunction 1#u64 := by
  obtain ⟨_,_,_,_,cpu,mem,other⟩ := frame b .WasmInsnExec n
  have ne : (index .DispatchHostFunction).val ≠ (index .WasmInsnExec).val := by
    unfold index
    rw [IScalar.hcast_val_eq, IScalar.hcast_val_eq, UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with he | he <;> rw [he] <;> decide
  have tr : tracker (charge b .WasmInsnExec n).2 .DispatchHostFunction =
      tracker b .DispatchHostFunction := by
    have h := other _ ne
    have a := read (charge b .WasmInsnExec n).2 .DispatchHostFunction
    have c := read b .DispatchHostFunction
    have bridge (p : BudgetImpl) : p.tracker.cost_trackers.to_slice.val = p.tracker.cost_trackers.val := by simp
    rw [bridge] at a c
    exact Option.some.inj (a.symm.trans (h.trans c))
  simp only [request, component, tr, rate, cpu, mem]

def view (p : Snapshot) : Budget.Outcome :=
  let s : Status := match p.1 with
    | .settlementError e | .dispatchError e => .Err e
    | .enterGetter => .Ok ()
  (result s, budget p.2.1)

theorem ordinary_prefix (b : BudgetImpl) (f : Fuel)
    (mode : b.is_in_shadow_mode = false) :
    ∃ out, before b f = .ok out ∧ view out =
      Budget.run (budget b)
        [request b .WasmInsnExec (scalar (FuelCounter.consumed (counter f))),
         request b .DispatchHostFunction 1#u64] := by
  refine ⟨_, before_refines b f, ?_⟩
  let n := scalar (FuelCounter.consumed (counter f))
  have stable := dispatch_stable b n
  have mode' := (frame b .WasmInsnExec n).2.2.2.1.trans mode
  have first := ordinary b .WasmInsnExec n mode
  have second := ordinary _ .DispatchHostFunction 1#u64 mode'
  rw [stable] at second
  unfold expected
  cases h : charge b .WasmInsnExec n with
  | mk s q =>
    rw [h] at first second
    rw [Budget.run, ← first]
    unfold n at h
    simp only [h]
    cases s with
    | Err e => rfl
    | Ok =>
      change _ = Budget.run (budget q) [request b .DispatchHostFunction 1#u64]
      change _ = Budget.charge (budget q) (request b .DispatchHostFunction 1#u64) at second
      rw [Budget.run, ← second]
      cases charge q .DispatchHostFunction 1#u64 with
      | mk t r => cases t <;> rfl
end ProductionMeter
#assert_module_standard_axioms
#emit_soroban_theorem_type ProductionMeter.written
#emit_soroban_theorem_type ProductionMeter.frame
#emit_soroban_theorem_type ProductionMeter.dispatch_stable
#emit_soroban_theorem_type ProductionMeter.ordinary_prefix
