import EndToEnd
import ChargeError

namespace SorobanUniversal.Sequence.MeterError
open Dataflow Joined Delivery TraceCells LiveSchedule Represented Correspondence
set_option linter.concreteInstances false

variable {H S T D : Type}

theorem maps (π : S → T) (x : Escalation.Hooks S) (y : Escalation.Hooks T)
    (sim : Escalation.Compatible π x y) (p : Metered.Phase) (e : ProductionFlow.Xdr) (s : S) :
    ((MeterError.convert (D := D) x p e s).1, π (MeterError.convert (D := D) x p e s).2) =
      MeterError.convert y p e (π s) := by
  by_cases eq : e = ProductionFlow.dirty
  · simp only [MeterError.convert, eq, ↓reduceIte, Escalation.construct]
    exact congrArg (fun t => ((⟨payload ProductionFlow.dirty, none⟩ : Err D), t))
      (congrArg Prod.snd (Escalation.effect_map sim (payload ProductionFlow.dirty) message s))
  · simp only [MeterError.convert, eq, ↓reduceIte]

/-- Specialize both conversion sites. The only diagnostic operation needed by
    a meter error is the dirty-caller branch of replenishment. -/
theorem compose
    (src : srbl_host30.soroban_env_host.vm.fuel_refillable.FuelRefillable Caller)
    (base : ProductionFlow.Methods)
    (ops : Validation.Operations (M H S) (Err D))
    [L : srbl_loan.Errors] [F : @srbl_loan.Factory L]
    (check : Validation.Operations (W H S) (Err D))
    (trap : Aeneas.Std.core.convert.From (Trap D) (Err D))
    (x : External H S D) (i : Dependencies H S D)
    (p : Getter (W H S) (Trap D) (Err D))
    (report : adapt x.report = i.inputs.report)
    (entry : Traced.SiteSim project x.sites.entry (hooks i.hooks).sites.entry)
    (ret : Traced.SiteSim project x.sites.ret (hooks i.hooks).sites.ret)
    (raise : ∀ bits s, ((x.escalate bits s).1, project (x.escalate bits s).2) =
      i.inputs.raise bits (project s))
    (cleanup : ∀ r s, project (x.cleanup r s) = p.cleanup r (project s))
    (frame : Option Nat) (π : S → T) (j : Dependencies H T D)
    (diag : Escalation.Related (keep (map π)) i.diagnostics j.diagnostics)
    (ctx : Context (W H T) (Trap D) (Err D))
    (call : ∀ req, Sim (Bridge.project (keep (map π))) (helper i.hooks req) (helper j.hooks req))
    (clean : ∀ outcome w, Bridge.project (keep (map π)) (p.cleanup outcome w) =
      ctx.cleanup outcome (Bridge.project (keep (map π)) w))
    (a : Escalation.Hooks (M H S)) (b : Escalation.Hooks (W H S)) (c : Escalation.Hooks (W H T))
    (live : Escalation.Compatible project a b)
    (modelDiag : Escalation.Compatible (Bridge.project (keep (map π))) b c)
    (s : M H S) :
    let model := reference {j with convert := MeterError.convert c} ctx
    let state := Bridge.project (keep (map π)) (project s)
    ∃ actual, Evaluation.evaluate src ops trap {x with chargeError := trapped a} frame s = .ok actual ∧
      (actual.1, Bridge.project (keep (map π)) (project actual.2)) = model.phases.invoke () state ∧
      ∀ w, actual.1 = .ok w →
        ∃ n, SorobanLean.Host.LedgerContext.getLedgerSequence (model.ledger (Traced.atRead model state)) = .ok n ∧
          w = SorobanLean.Host.Value.fromU32 n :=
  Evaluation.compose src base ops check trap {x with chargeError := trapped a}
    {i with convert := MeterError.convert b} p
    ⟨report, entry, ret, related a b live i, raise, cleanup⟩ frame π
    {j with convert := MeterError.convert c} diag ctx call (maps _ b c modelDiag) clean s

end SorobanUniversal.Sequence.MeterError
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.MeterError.maps
#emit_soroban_theorem_type SorobanUniversal.Sequence.MeterError.compose
