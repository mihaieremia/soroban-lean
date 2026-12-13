import MeterBridge
import Preserve
import TrapProof

namespace SorobanUniversal.Sequence.Delivery
open Joined Bridge TrapTransport srbl_Body srbl_loan
set_option linter.concreteInstances false

variable {P M S T D : Type}

/-- Preserve the exact error, including diagnostic data, inside the host
    variant. The box and dynamic type rules are inherited from TrapTransport. -/
abbrev Payload (D : Type) := fun _ : Unit => Err D
abbrev Trap (D : Type) := Reason (Payload D)
abbrev Raise (P D : Type) := Aeneas.Std.U64 → P → Err D × P

def escalate (raise : Raise P D) (e : Err D) : Step P (Trap D) (Trap D) := fun s =>
  let (h, t) := raise e.error s
  (.ok (.host ⟨(), h⟩), t)

theorem payload (raise : Raise P D) (e : Err D) (s : P) (frame : Option Nat) :
    let (h, t) := raise e.error s
    let box : Sigma (Payload D) := ⟨(), h⟩
    escalate raise e s = (.ok (reason (route frame box)), t) ∧
    execute (want := ()) frame validation (.input box) = some (.done (.found h)) := by
  dsimp only
  exact ⟨by cases frame <;> rfl, exact_payload (P := Payload D) frame () _⟩

theorem propagate (π : P → M) (x : Raise P D) (y : Raise M D)
    (diag : ∀ bits s, ((x bits s).1, π (x bits s).2) = y bits (π s)) (e : Err D) :
    Sim π (escalate x e) (escalate y e) := by
  intro s
  unfold escalate
  rw [← diag]

variable [C : CallerModel] [L : Errors] [F : @Factory L]

def loan (c : C.value) :
    {_u : Unit // srbl_loan.soroban_env_common.vmcaller_env.VmCaller.try_mut
      (T := State S) (some c) = .ok (.Ok c, CallerProof.restore (E := L) c)} :=
  ⟨(), @CallerProof.try_some C (types S (Err D)) L F c⟩

def ready (token : State S → C.value) : Step (State S) (Trap D) Unit := fun s =>
  (.ok (loan (S := S) (D := D) (token s)).val, s)

def prod (raise : Raise (State S) D) (token : State S → C.value)
    (p : Getter (State S) (Trap D) (Err D)) : Getter (State S) (Trap D) (Err D) :=
  {p with escalate := escalate raise, accessCaller := ready token}

def model (raise : Raise (State T) D)
    (c : Context (State T) (Trap D) (Err D)) : Context (State T) (Trap D) (Err D) :=
  {c with escalate := escalate raise, accessCaller := stop (.ok ())}

theorem compose (ops : Validation.Operations (State S) (Err D))
    (trap : Aeneas.Std.core.convert.From (Trap D) (Err D)) (π : S → T)
    (rp : Report S (Err D)) (rm : Report T (Err D))
    (diag : ReportSim π rp rm) (c : Context (State T) (Trap D) (Err D))
    (p : Getter (State S) (Trap D) (Err D))
    (x : Traced.Sites (State S) (Trap D) D) (y : Traced.Sites (State T) (Trap D) D)
    (entry : Traced.SiteSim (project π) x.entry y.entry)
    (ret : Traced.SiteSim (project π) x.ret y.ret)
    (a : Metered.Access (State S) (Trap D)) (b : Metered.Access (State T) (Trap D))
    (meter : Metered.Related (project π) a b)
    (r : Raise (State S) D) (m : Raise (State T) D)
    (escalation : ∀ bits s, ((r bits s).1, project π (r bits s).2) = m bits (project π s))
    (token : State S → C.value)
    (cleanup : ∀ err s, project π (p.cleanup err s) = c.cleanup err (project π s)) :
    let actual := install (Checked.phases ops trap
      (Traced.traced x (Metered.production a (prod r token p)))) rp
    let ctx := context rm (normal (Checked.model (Traced.tracedModel y (Metered.model b (model m c)))))
    Sim (project π) (actual.invoke ()) (ctx.phases.invoke ()) ∧
    ∀ s w, (actual.invoke () s).1 = .ok w →
      ∃ n, SorobanLean.Host.LedgerContext.getLedgerSequence
        (ctx.ledger (Traced.atRead ctx (project π s))) = .ok n ∧ w = SorobanLean.Host.Value.fromU32 n :=
  Metered.compose ops trap π rp rm diag (model m c) (prod r token p) x y entry ret a b meter
    (propagate _ _ _ escalation) (fun _ => rfl) cleanup

end SorobanUniversal.Sequence.Delivery
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Delivery.payload
#emit_soroban_theorem_type SorobanUniversal.Sequence.Delivery.propagate
#emit_soroban_theorem_type SorobanUniversal.Sequence.Delivery.compose
