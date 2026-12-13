import EventFlow

namespace SorobanUniversal.Sequence.Escalation
open Aeneas.Std Failure.Diagnostic Joined Bridge Delivery
set_option linter.concreteInstances false

variable {S T D : Type}

/-- State contains the current contract sampled during the contract stage.
    The append occurs immediately after the final charge, before cleanup. -/
structure Hooks (S : Type) where
  ops : Ops S
  sampled : S → Option (BitVec 256)
  pushEvent : DiagnosticEvent → S → S

def adapt (h : Hooks S) (bits : U64) (msg : String) : Ops S :=
  {h.ops with stage := fun stage s =>
    match stage with
    | .charge =>
      match h.ops.stage .charge s with
      | (false, t) => (false, t)
      | (true, t) => (true, h.pushEvent (event (h.sampled t) bits msg) t)
    | other => h.ops.stage other s}

theorem symbol_exact :
    SorobanLean.Host.SymbolCodec.encodeSmall symbolName.toUTF8 = .ok symbolWord := by
  rfl

theorem pushed (h : Hooks S) (bits : U64) (msg : String) (s t : S)
    (charged : h.ops.stage .charge s = (true, t)) :
    (adapt h bits msg).stage .charge s =
      (true, h.pushEvent ⟨h.sampled t, [184138151694, bits.bv], [msg.toUTF8], true⟩ t) := by
  simp only [adapt, charged]
  rfl

theorem rejected (h : Hooks S) (bits : U64) (msg : String) (s t : S)
    (failed : h.ops.stage .charge s = (false, t)) :
    (adapt h bits msg).stage .charge s = (false, t) := by
  simp only [adapt, failed]

def effect (h : Hooks S) (bits : U64) (msg : String) (s : S) : Bool × S :=
  let ops := adapt h bits msg
  debug ops (attempt ops build push) s

def construct (h : Hooks S) (bits : U64) (msg : String) (s : S) : Err D × S :=
  (⟨bits, none⟩, (effect h bits msg s).2)

theorem extracted (h : Hooks S) (bits : U64) (msg : String) (s : S) :
    run (D := D) (adapt h bits msg) build push () bits s =
      .ok ((construct (D := D) h bits msg s).1, (effect h bits msg s).1,
           (construct (D := D) h bits msg s).2) := by
  rw [preserve]
  rfl

theorem emitted (h : Hooks S) (bits : U64) (msg : String) (s t u v w x y : S)
    (gate : h.ops.debug s = (true, t)) (borrowed : h.ops.borrowEvents t = (true, u))
    (gate₂ : h.ops.debug u = (true, v))
    (built : steps (adapt h bits msg) build v = (true, w))
    (gate₃ : h.ops.debug w = (true, x))
    (paid : h.ops.stage .charge x = (true, y)) :
    effect h bits msg s =
      (true, h.ops.restore (h.ops.releaseEvents (h.ops.restore (h.ops.restore
        (h.pushEvent ⟨h.sampled y, [184138151694, bits.bv], [msg.toUTF8], true⟩ y))))) := by
  have recd := charged_attempt (adapt h bits msg) u v w x _ gate₂ built gate₃
    (pushed h bits msg x y paid)
  have enabled : (adapt h bits msg).debug s = (true,t) := gate
  have ready : (adapt h bits msg).borrowEvents t = (true,u) := borrowed
  simp only [effect, debug, enabled, attempt, ready, recd]
  rfl

/-- Only the two Context/InternalError actions occur in the pinned getter.
    The ledger frame is observed at the callback's actual borrow flag. -/
abbrev Factory (S : Type) := State S → U64 → String → Hooks S

def report (f : Factory S) : Report S (Err D) := fun action s =>
  let msg := match action with
    | .error _ _ text | .err _ _ text => text
    | .read _ => ""
  construct (f s 30064771587#u64 msg) 30064771587#u64 msg s.rest

def raiseTrap (f : Factory S) : Raise (State S) D := fun bits s =>
  let r := construct (D := D) (f s bits trapMessage) bits trapMessage s.rest
  (r.1, {s with rest := r.2})

theorem busy_exact (f : Factory S) (s : State S) (unavailable : ¬ LedgerBorrow.available s.flag) :
    borrow (report (D := D) f) s =
      (.error ⟨30064771587#u64, none⟩, {s with rest :=
        (effect (f s 30064771587#u64 busyMessage) 30064771587#u64 busyMessage s.rest).2}) := by
  rw [borrow, ite_eq_right unavailable]
  rfl

theorem missing_exact (f : Factory S) (s : State S) :
    missing (report (D := D) f) s =
      (⟨30064771587#u64, none⟩, {s with rest :=
        (effect (f {s with flag := s.flag + 1} 30064771587#u64 missingMessage)
          30064771587#u64 missingMessage s.rest).2}) := by
  rfl

theorem escalate_exact (f : Factory S) (e : Err D) (s : State S) :
    escalate (raiseTrap f) e s =
      (.ok (.host ⟨(), ⟨e.error, none⟩⟩), {s with rest :=
        (effect (f s e.error "escalating error to VM trap from failed host function call: get_ledger_sequence")
          e.error "escalating error to VM trap from failed host function call: get_ledger_sequence" s.rest).2}) := by
  rfl

def Maps (π : S → T) (a : S → Bool × S) (b : T → Bool × T) : Prop :=
  ∀ s, (a s).map id π = b (π s)

structure Compatible (π : S → T) (a : Hooks S) (b : Hooks T) : Prop where
  gate : Maps π a.ops.debug b.ops.debug
  restore : ∀ s, π (a.ops.restore s) = b.ops.restore (π s)
  borrow : Maps π a.ops.borrowEvents b.ops.borrowEvents
  release : ∀ s, π (a.ops.releaseEvents s) = b.ops.releaseEvents (π s)
  stage : ∀ step, Maps π (a.ops.stage step) (b.ops.stage step)
  sampled : ∀ s, a.sampled s = b.sampled (π s)
  append : ∀ e s, π (a.pushEvent e s) = b.pushEvent e (π s)

variable {π : S → T} {a : Hooks S} {b : Hooks T}

theorem steps_map (c : Compatible π a b) (bits : U64) (msg : String) (ls : List Stage) :
    Maps π (steps (adapt a bits msg) ls) (steps (adapt b bits msg) ls) := by
  have one (step : Stage) : Maps π ((adapt a bits msg).stage step) ((adapt b bits msg).stage step) := by
    cases step <;> try exact c.stage _
    intro s
    simp only [adapt, ← c.stage .charge s]
    cases a.ops.stage .charge s with
    | mk x t => cases x <;> simp [c.sampled, c.append]
  induction ls with
  | nil => intro s; rfl
  | cons hd tl ih =>
    intro s
    rw [steps, steps, ← one hd s]
    cases (adapt a bits msg).stage hd s with
    | mk x t => cases x
                · rfl
                · exact ih t

theorem effect_map (c : Compatible π a b) (bits : U64) (msg : String) :
    Maps π (effect a bits msg) (effect b bits msg) := by
  have gate {x : S → Bool × S} {y : T → Bool × T} (h : Maps π x y) :
      Maps π (debug (adapt a bits msg) x) (debug (adapt b bits msg) y) := by
    intro s
    simp only [debug, show (adapt a bits msg).debug = a.ops.debug from rfl,
      show (adapt b bits msg).debug = b.ops.debug from rfl, ← c.gate s]
    cases a.ops.debug s with
    | mk k t => cases k
                · rfl
                · dsimp only [Prod.map, id]; rw [← h t]; cases x t; simp [adapt, c.restore]
  have recorded : Maps π (record (adapt a bits msg) build push) (record (adapt b bits msg) build push) := by
    apply gate
    intro s
    dsimp only
    rw [← steps_map c bits msg build s]
    cases steps (adapt a bits msg) build s with
    | mk k t => cases k
                · rfl
                · exact gate (steps_map c bits msg push) t
  apply gate
  intro s
  simp only [show (adapt a bits msg).borrowEvents = a.ops.borrowEvents from rfl,
    show (adapt b bits msg).borrowEvents = b.ops.borrowEvents from rfl, ← c.borrow s]
  cases a.ops.borrowEvents s with
  | mk k t => cases k
              · rfl
              · dsimp only [Prod.map, id]; rw [← recorded t]; cases record (adapt a bits msg) build push t; simp [adapt, c.release]

def Related (π : S → T) (f : Factory S) (g : Factory T) : Prop :=
  ∀ s bits msg, Compatible π (f s bits msg) (g (project π s) bits msg)

variable {f : Factory S} {g : Factory T}

theorem reports (h : Related π f g) : ReportSim π (report (D := D) f) (report g) := by
  intro action s
  unfold report construct
  dsimp only [project]
  congr 1
  exact congrArg Prod.snd (effect_map (h s _ _) _ _ s.rest)

theorem raises (h : Related π f g) (bits : U64) (s : State S) :
    ((raiseTrap (D := D) f bits s).1, project π (raiseTrap (D := D) f bits s).2) =
      raiseTrap g bits (project π s) := by
  unfold raiseTrap construct
  dsimp only [project]
  rw [show π (effect (f s bits trapMessage) bits trapMessage s.rest).2 =
    (effect (g (project π s) bits trapMessage) bits trapMessage (π s.rest)).2 from
    congrArg Prod.snd (effect_map (h s bits trapMessage) bits trapMessage s.rest)]
  rfl

end SorobanUniversal.Sequence.Escalation
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Escalation.symbol_exact
#emit_soroban_theorem_type SorobanUniversal.Sequence.Escalation.pushed
#emit_soroban_theorem_type SorobanUniversal.Sequence.Escalation.rejected
#emit_soroban_theorem_type SorobanUniversal.Sequence.Escalation.extracted
#emit_soroban_theorem_type SorobanUniversal.Sequence.Escalation.emitted
#emit_soroban_theorem_type SorobanUniversal.Sequence.Escalation.busy_exact
#emit_soroban_theorem_type SorobanUniversal.Sequence.Escalation.missing_exact
#emit_soroban_theorem_type SorobanUniversal.Sequence.Escalation.escalate_exact
#emit_soroban_theorem_type SorobanUniversal.Sequence.Escalation.steps_map
#emit_soroban_theorem_type SorobanUniversal.Sequence.Escalation.effect_map
#emit_soroban_theorem_type SorobanUniversal.Sequence.Escalation.reports
#emit_soroban_theorem_type SorobanUniversal.Sequence.Escalation.raises
