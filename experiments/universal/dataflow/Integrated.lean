import Connect
import Escalation

namespace SorobanUniversal.Sequence.Dataflow
open Joined Delivery LiveSchedule TraceCells Bridge srbl_Body srbl_loan
set_option linter.concreteInstances false

variable {S T H D : Type}

structure Dependencies (H S D : Type) where
  diagnostics : Escalation.Factory (Resources × Cells H × S)
  hooks : Methods H S D
  convert : ChargeError H S D
  lookupTrap : Word → Trap D
  badSignature : Trap D

def Dependencies.inputs (i : Dependencies H S D) : Inputs H S D :=
  ⟨Escalation.report i.diagnostics, i.hooks, i.convert, Escalation.raiseTrap i.diagnostics,
   i.lookupTrap, i.badSignature⟩

def runtime (i : Dependencies H S D) (c : Caller)
    (cleanup : Except (Trap D) Word → W H S → W H S) :=
  release cleanup (fun s => (CallbackOperands.generated (ops i.inputs) c s).result)

def reference (j : Dependencies H T D) (ctx : Context (W H T) (Trap D) (Err D)) :=
  context j.inputs.report (normal (Checked.model (Traced.tracedModel (hooks j.hooks).sites
    (Metered.model (access (convert j.inputs)) (model j.inputs.raise ctx)))))

local instance : CallerModel := ⟨Caller⟩
variable [L : Errors] [F : @Factory L]
include L F

theorem compose (check : Validation.Operations (W H S) (Err D))
    (trap : Aeneas.Std.core.convert.From (Trap D) (Err D))
    (π : S → T) (i : Dependencies H S D) (j : Dependencies H T D)
    (diag : Escalation.Related (keep (map π)) i.diagnostics j.diagnostics)
    (ctx : Context (W H T) (Trap D) (Err D))
    (p : Getter (W H S) (Trap D) (Err D))
    (callback : ∀ req, Sim (project (keep (map π))) (helper i.hooks req) (helper j.hooks req))
    (err : ∀ phase e s, ((i.convert phase e s).1, project (keep (map π)) (i.convert phase e s).2) =
      j.convert phase e (project (keep (map π)) s))
    (c : Caller)
    (cleanup : ∀ outcome s, project (keep (map π)) (p.cleanup outcome s) =
      ctx.cleanup outcome (project (keep (map π)) s)) :
    let actual := runtime i c p.cleanup
    let m := reference j ctx
    Sim (project (keep (map π))) actual (m.phases.invoke ()) ∧
    ∀ s w, (actual s).1 = .ok w →
      ∃ n, SorobanLean.Host.LedgerContext.getLedgerSequence
        (m.ledger (Traced.atRead m (project (keep (map π)) s))) = .ok n ∧ w = SorobanLean.Host.Value.fromU32 n := by
  let token : W H S → Caller := fun s => CallerFuel.put c s.rest.1.fuel
  have hc : ∀ phase e s, ((convert i.inputs phase e s).1,
      project (keep (map π)) (convert i.inputs phase e s).2) =
      convert j.inputs phase e (project (keep (map π)) s) := by
    intro phase e s
    simp only [convert, Dependencies.inputs, ← err]
  have sim := TraceCells.compose check trap π i.inputs.report j.inputs.report
    (Escalation.reports diag) ctx p (hooks i.hooks) (hooks j.hooks)
    (fun _ => callback none) (fun r => callback (some r))
    (convert i.inputs) (convert j.inputs) hc i.inputs.raise j.inputs.raise
    (Escalation.raises diag) token cleanup
  unfold runtime
  rw [← result i.inputs check trap p token c]
  exact sim

end SorobanUniversal.Sequence.Dataflow
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Dataflow.compose
