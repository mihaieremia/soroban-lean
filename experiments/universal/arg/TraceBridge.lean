import ReturnBridge
import Gate

namespace SorobanUniversal.Sequence.Traced
open Bridge Joined TraceFlow

variable {P M S T E D A : Type}

/-- Disabling tracing is checked before each hook. Hook presence denotes the
    outcome of its borrow after the disable check, if reached. -/
structure Site (P E A : Type) where
  disable : P → Read
  hook : P → Read
  event : P → Event → P
  call : A → Step P E Unit

def step (site : Site P E A) (a : A) : Step P E Unit := fun s =>
  let d := site.disable s
  let h := site.hook s
  let t := (events d h).foldl site.event s
  if d ≠ .yes ∧ h = .yes then site.call a t else (.ok (), t)

theorem extracted_step (site : Site P E A) (a : A) (s : P) :
    invoke extracted (site.disable s) (site.hook s) site.event
      (fun t => (site.call a t).swap) s = some ((step site a s).swap) := by
  rw [gate]
  unfold step
  dsimp only
  split <;> rfl

structure SiteSim (π : P → M) (x : Site P E A) (y : Site M E A) : Prop where
  disable : ∀ s, x.disable s = y.disable (π s)
  hook : ∀ s, x.disable s ≠ .yes → x.hook s = y.hook (π s)
  event : ∀ s e, π (x.event s e) = y.event (π s) e
  call : ∀ a, Sim π (x.call a) (y.call a)

theorem simulate (π : P → M) (x : Site P E A) (y : Site M E A)
    (h : SiteSim π x y) (a : A) : Sim π (step x a) (step y a) := by
  have move (s : P) (es : List Event) :
      π (es.foldl x.event s) = es.foldl y.event (π s) := by
    induction es generalizing s with
    | nil => rfl
    | cons e es ih => simp only [List.foldl_cons, ih, h.event]
  intro s
  unfold step
  dsimp only
  by_cases d : x.disable s = .yes
  · simp [← h.disable s, d, events, h.event]
  · rw [← h.disable s, ← h.hook s d, ← move]
    split
    · exact h.call a _
    · rfl

/-- The selected sequence comes from the ledger seen at body entry. A
    lifecycle hook may have changed the ledger since dispatch started. -/
def atRead (c : Context M E A) (s : M) : M :=
  (c.charge (c.returnFuel (c.enter s).2).2).2

theorem read_time (c : Context M E A) (s : M) (word : Word)
    (ok : (c.phases.invoke () s).1 = .ok word) :
    ∃ n, SorobanLean.Host.LedgerContext.getLedgerSequence (c.ledger (atRead c s)) = .ok n ∧
      word = SorobanLean.Host.Value.fromU32 n := by
  unfold Phases.invoke release at ok
  obtain ⟨_, _, h⟩ := bind_success ok
  obtain ⟨_, _, h⟩ := bind_success h
  obtain ⟨_, _, h⟩ := bind_success h
  obtain ⟨_, _, h⟩ := bind_success h
  obtain ⟨r, hr, h⟩ := bind_success h
  obtain ⟨_, _, h⟩ := bind_success h
  obtain ⟨n, rfl, eq⟩ := returned c _ word r h
  exact ⟨n, ((body_success c (atRead c s) n).mp hr).2, eq⟩

structure Sites (P E D : Type) where
  entry : Site P E Unit
  ret : Site P E (Except (Err D) Bits)

def traced (sites : Sites P E D) (p : Getter P E (Err D)) : Getter P E (Err D) :=
  {p with enter := step sites.entry, traceReturn := step sites.ret}

def tracedModel (sites : Sites M E D) (c : Context M E (Err D)) : Context M E (Err D) :=
  {c with enter := step sites.entry (), traceReturn := step sites.ret}

structure Rest (π : P → M) (p : Getter P E (Err D)) (c : Context M E (Err D)) : Prop where
  returnFuel : Sim π p.returnFuel c.returnFuel
  charge : Sim π p.charge c.charge
  escalate : ∀ h, Sim π (p.escalate h) (c.escalate h)
  accessCaller : Sim π p.accessCaller c.accessCaller
  refill : Sim π p.refill c.refill
  cleanup : ∀ r s, π (p.cleanup r s) = c.cleanup r (π s)

theorem compose (ops : Validation.Operations (State S) (Err D))
    (trap : Aeneas.Std.core.convert.From E (Err D)) (π : S → T)
    (rp : Report S (Err D)) (rm : Report T (Err D))
    (diag : ReportSim π rp rm) (c : Context (State T) E (Err D))
    (p : Getter (State S) E (Err D))
    (x : Sites (State S) E D) (y : Sites (State T) E D)
    (entry : SiteSim (project π) x.entry y.entry)
    (ret : SiteSim (project π) x.ret y.ret)
    (pending : Rest (project π) p c) :
    let actual := install (Checked.phases ops trap (traced x p)) rp
    let m := context rm (normal (Checked.model (tracedModel y c)))
    Sim (project π) (actual.invoke ()) (m.phases.invoke ()) ∧
    ∀ s w, (actual.invoke () s).1 = .ok w →
      ∃ n, SorobanLean.Host.LedgerContext.getLedgerSequence (m.ledger (atRead m (project π s))) =
        .ok n ∧ w = SorobanLean.Host.Value.fromU32 n := by
  have proof := Checked.duties ops trap π rp rm diag (tracedModel y c) (traced x p)
    ⟨fun _ => simulate _ _ _ entry (), pending.returnFuel, pending.charge,
     simulate _ _ _ ret, pending.escalate, pending.accessCaller, pending.refill, pending.cleanup⟩
  refine ⟨proof.invoke (), ?_⟩
  intro s w h
  apply read_time
  rw [← proof.invoke () s]
  exact h

end SorobanUniversal.Sequence.Traced
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Traced.extracted_step
#emit_soroban_theorem_type SorobanUniversal.Sequence.Traced.simulate
#emit_soroban_theorem_type SorobanUniversal.Sequence.Traced.read_time
#emit_soroban_theorem_type SorobanUniversal.Sequence.Traced.compose
