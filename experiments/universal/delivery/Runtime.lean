import Installed
import Defaults

namespace SorobanUniversal.Sequence.Runtime
open Aeneas Aeneas.Std srbl_host30 ProductionFlow Metered LiveSchedule CallerFuel
open soroban_env_host.budget soroban_wasmi.store soroban_env_host.vm.fuel_refillable
open BudgetWriteback
set_option linter.concreteInstances false

variable [p : StoreProjection] (src : FuelRefillable C) (base : Methods) (c : C) (e : Xdr)
    (conversion : on c = false → p.convert .FuelMeteringDisabled = .ok e)

def execute (b : Budget) : Phase → Result (Reply Unit × C)
  | .settlement => FuelRefillable.return_fuel_to_host.default (installed src) c b
  | .dispatch => do
    let r ← b.charge .DispatchHostFunction none
    Result.ok (r, c)
  | .replenish => FuelRefillable.add_fuel_to_vm.default (installed src) c b

include conversion base

theorem dispatch (h : Heap) (ptr : Nat) (phase : Phase) :
    let i := load h ptr (counter c) (disabled c e) phase
    let out := outcome i phase
    execute src c i.budget phase = .ok (out.1, put c out.2.1) ∧
    mutate h ptr (counter c) (disabled c e) phase = .ok (setValue h ptr out.2.2) := by
  refine ⟨?_, mutation _ _ _ _ _⟩
  cases phase <;> simp only [execute, settle_eq src base c e conversion,
    replenish_eq src base c e conversion, ProductionFlow.returned, supplied, ProductionFlow.single, unpack,
    bind_ok, outcome] <;> rfl

/-- Feed the result from the caller and the actual writeback witness to
    the schedule, with exactly the same post-state on the error path. -/
theorem transition {S E : Type} (convert : Convert S E) (s : World S)
    (fuel : s.rest.1.fuel = counter c) (flag : s.rest.1.disabled = disabled c e)
    (phase : Phase) :
    let i := (access convert).load phase s
    let r := s.rest.1
    ∃ status caller heap,
      execute src c i.budget phase = .ok (status, caller) ∧
      mutate r.heap r.ptr r.fuel r.disabled phase = .ok heap ∧
      let next := {s with rest := ({r with heap := heap, fuel := counter caller}, s.rest.2)}
      Metered.step (access convert) phase s =
        match status with
        | .Ok _ => (.ok (), next)
        | .Err err =>
          let (fault, t) := convert phase err next
          (.error fault, t) := by
  let r := s.rest.1
  let out := outcome (load r.heap r.ptr r.fuel r.disabled phase) phase
  refine ⟨out.1, put c out.2.1, setValue r.heap r.ptr out.2.2, ?_, mutation _ _ _ _ _, ?_⟩
  · dsimp only [access, out, r]
    rw [fuel, flag]
    exact (dispatch src base c e conversion _ _ _).1
  · exact (committed convert s phase).2

end SorobanUniversal.Sequence.Runtime
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Runtime.dispatch
#emit_soroban_theorem_type SorobanUniversal.Sequence.Runtime.transition
