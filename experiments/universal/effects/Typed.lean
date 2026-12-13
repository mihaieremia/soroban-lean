import Retain

namespace SorobanUniversal.Sequence.Writes
open Dataflow Joined Delivery TraceCells LiveSchedule Represented Correspondence
set_option linter.concreteInstances false

variable {H S D : Type}
variable (src : srbl_host30.soroban_env_host.vm.fuel_refillable.FuelRefillable Caller)
    (base : ProductionFlow.Methods)
    (ops : Validation.Operations (M H S) (Err D))
    [L : srbl_loan.Errors] [F : @srbl_loan.Factory L]
    (check : Validation.Operations (W H S) (Err D))
    (trap : Aeneas.Std.core.convert.From (Trap D) (Err D))
    (f : Effects H S D)

include check base

theorem typed (frame : Option Nat) (ctx : Context (W H S) (Trap D) (Err D))
    (clean : ∀ r w, fixed (ctx.cleanup r w) = fixed w) (s : M H S) :
    let model := reference (inputs f) ctx
    let state := project s
    ∃ actual, Evaluation.evaluate src ops trap (external f ctx.cleanup) frame s = .ok actual ∧
      (actual.1, project actual.2) = model.phases.invoke () state ∧
      ∀ w, actual.1 = .ok w →
        ∃ n, SorobanLean.Host.LedgerContext.getLedgerSequence (model.ledger (Traced.atRead model state)) = .ok n ∧
          w = SorobanLean.Host.Value.fromU32 n := by
  let i := inputs f
  let p := (reference i ctx).phases
  exact Evaluation.compose src base ops check trap _ i p (related f p clean) frame id i
    (fun _ _ _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩) ctx
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) s

end SorobanUniversal.Sequence.Writes
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Writes.typed
