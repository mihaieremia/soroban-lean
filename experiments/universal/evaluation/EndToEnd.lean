import Execution

namespace SorobanUniversal.Sequence.Evaluation
open Dataflow Joined Delivery TraceCells LiveSchedule Represented Correspondence
set_option linter.concreteInstances false

variable {H S T D : Type}
variable (src : srbl_host30.soroban_env_host.vm.fuel_refillable.FuelRefillable Caller)
    (base : ProductionFlow.Methods)
    (ops : Validation.Operations (M H S) (Err D))
    [L : srbl_loan.Errors] [F : @srbl_loan.Factory L]
    (check : Validation.Operations (W H S) (Err D))
    (trap : Aeneas.Std.core.convert.From (Trap D) (Err D))
    (x : External H S D) (i : Dependencies H S D)
    (p : Getter (W H S) (Trap D) (Err D)) (rel : Related x i p)


include check base rel

theorem compose (frame : Option Nat) (π : S → T) (j : Dependencies H T D)
    (diag : Escalation.Related (keep (map π)) i.diagnostics j.diagnostics)
    (ctx : Context (W H T) (Trap D) (Err D))
    (call : ∀ req, Sim (Bridge.project (keep (map π))) (helper i.hooks req) (helper j.hooks req))
    (err : ∀ phase e w, ((i.convert phase e w).1, Bridge.project (keep (map π)) (i.convert phase e w).2) =
      j.convert phase e (Bridge.project (keep (map π)) w))
    (clean : ∀ outcome w, Bridge.project (keep (map π)) (p.cleanup outcome w) =
      ctx.cleanup outcome (Bridge.project (keep (map π)) w))
    (s : M H S) :
    let model := reference j ctx
    let state := Bridge.project (keep (map π)) (project s)
    ∃ actual, evaluate src ops trap x frame s = .ok actual ∧
      (actual.1, Bridge.project (keep (map π)) (project actual.2)) = model.phases.invoke () state ∧
      ∀ w, actual.1 = .ok w →
        ∃ n, SorobanLean.Host.LedgerContext.getLedgerSequence (model.ledger (Traced.atRead model state)) = .ok n ∧
          w = SorobanLean.Host.Value.fromU32 n :=
  ⟨machine x s, total src base ops trap x frame s,
    Correspondence.compose check trap x i p rel π j diag ctx call err clean s⟩

end SorobanUniversal.Sequence.Evaluation
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Evaluation.compose
