import Runtime
import Conversion

namespace SorobanUniversal.Sequence.Runtime
open Aeneas Aeneas.Std srbl_host30 ProductionFlow Metered LiveSchedule CallerFuel
open soroban_env_host.budget soroban_wasmi.store soroban_env_host.vm.fuel_refillable
open BudgetWriteback
set_option linter.concreteInstances false

local instance : StoreProjection := DisabledMeter.projection

/-- All three phase transitions for the caller, including disabled metering.
    The concrete counter and configuration must represent the scheduled state. -/
theorem linked (src : FuelRefillable C) (base : Methods) (c : C)
    {S E : Type} (convert : Convert S E) (s : World S)
    (fuel : s.rest.1.fuel = counter c) (flag : s.rest.1.disabled = disabled c (1, 6))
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
  exact transition src base c (1, 6) (fun _ => DisabledMeter.projected) convert s fuel flag phase

end SorobanUniversal.Sequence.Runtime
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Runtime.linked
