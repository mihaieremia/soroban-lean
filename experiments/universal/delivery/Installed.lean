import Delivery
import LiveSchedule

namespace SorobanUniversal.Sequence.Installed
open Joined Bridge Delivery LiveSchedule srbl_Body srbl_loan
set_option linter.concreteInstances false
variable {S T D : Type} [C : CallerModel] [L : Errors] [F : @Factory L]

theorem compose (ops : Validation.Operations (World S) (Err D))
    (trap : Aeneas.Std.core.convert.From (Trap D) (Err D)) (π : S → T)
    (rp : Report (Resources × S) (Err D)) (rm : Report (Resources × T) (Err D))
    (diag : ReportSim (keep π) rp rm) (c : Context (World T) (Trap D) (Err D))
    (p : Getter (World S) (Trap D) (Err D))
    (x : Traced.Sites (World S) (Trap D) D) (y : Traced.Sites (World T) (Trap D) D)
    (entry : Traced.SiteSim (project (keep π)) x.entry y.entry)
    (ret : Traced.SiteSim (project (keep π)) x.ret y.ret)
    (cx : Convert S (Trap D)) (cy : Convert T (Trap D))
    (convert : ∀ phase e s, ((cx phase e s).1, project (keep π) (cx phase e s).2) =
      cy phase e (project (keep π) s))
    (r : Raise (World S) D) (m : Raise (World T) D)
    (escalation : ∀ bits s, ((r bits s).1, project (keep π) (r bits s).2) = m bits (project (keep π) s))
    (token : World S → C.value)
    (cleanup : ∀ err s, project (keep π) (p.cleanup err s) = c.cleanup err (project (keep π) s)) :
    let actual := install (Checked.phases ops trap
      (Traced.traced x (Metered.production (access cx) (prod r token p)))) rp
    let ctx := context rm (normal (Checked.model (Traced.tracedModel y (Metered.model (access cy) (model m c)))))
    Sim (project (keep π)) (actual.invoke ()) (ctx.phases.invoke ()) ∧
    ∀ s w, (actual.invoke () s).1 = .ok w →
      ∃ n, SorobanLean.Host.LedgerContext.getLedgerSequence
        (ctx.ledger (Traced.atRead ctx (project (keep π) s))) = .ok n ∧ w = SorobanLean.Host.Value.fromU32 n :=
  Delivery.compose ops trap (keep π) rp rm diag c p x y entry ret _ _
    (related π cx cy convert) r m escalation token cleanup

end SorobanUniversal.Sequence.Installed
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Installed.compose
