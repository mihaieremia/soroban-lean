import SorobanLean.ProofAudit
import SorobanLean.Host.Value

/-!
Simulation of the dispatch macro in soroban-env-host 30.0.1. This file
organizes proof obligations. It cannot certify that Rust follows the
schedule or that a choice of state projection is faithful.
-/
namespace SorobanUniversal

abbrev Word := SorobanLean.Host.Value.Word

/-- State is returned even on a trap. E includes the complete trap payload. -/
abbrev Step (S E A : Type) := S → Except E A × S

variable {P M S E H A B R Raw : Type}

def stop (r : Except E A) : Step S E A := fun s => (r, s)

def bindStep (x : Step S E A) (f : A → Step S E B) : Step S E B := fun s =>
  match x s with
  | (.error e, t) => (.error e, t)
  | (.ok a, t) => f a t

def release (cleanup : Except E A → S → S) (x : Step S E A) : Step S E A := fun s =>
  let (out, t) := x s
  (out, cleanup out t)

/-- Quantifying over every state precludes assuming only favorable inputs.
The projection supplies a related model state for every production state. -/
def Sim (π : P → M) (x : Step P E A) (y : Step M E A) : Prop :=
  ∀ p, ((x p).1, π (x p).2) = y (π p)

theorem Sim.stop (π : P → M) (r : Except E A) :
    Sim π (SorobanUniversal.stop r) (SorobanUniversal.stop r) := fun _ => rfl

theorem Sim.bind {π : P → M} {x : Step P E A} {y : Step M E A}
    {f : A → Step P E B} {g : A → Step M E B}
    (h : Sim π x y) (k : ∀ a, Sim π (f a) (g a)) :
    Sim π (bindStep x f) (bindStep y g) := by
  intro p
  unfold bindStep
  rw [← h p]
  cases x p with
  | mk out t =>
    cases out with
    | error => rfl
    | ok a => exact k a t

theorem Sim.release {π : P → M} {x : Step P E A} {y : Step M E A}
    {f : Except E A → P → P} {g : Except E A → M → M}
    (h : Sim π x y) (k : ∀ r p, π (f r p) = g r (π p)) :
    Sim π (SorobanUniversal.release f x) (SorobanUniversal.release g y) := by
  intro p
  unfold SorobanUniversal.release
  rw [← h p]
  exact Prod.ext rfl (k _ _)

/-- H is the full host error. An inner error is pending and must pass
through later phases. An outer error returns immediately, retaining state.
Trace phases include their enablement checks. -/
structure Phases (S E H Raw A R : Type) where
  enter : Raw → Step S E Unit
  returnFuel : Step S E Unit
  charge : Step S E Unit
  admit : Raw → Step S E A
  body : A → Step S E (Except H R)
  traceReturn : Except H R → Step S E Unit
  augment : Except H R → Step S E (Except H R)
  checkReturn : R → Step S E Unit
  marshal : R → Step S E (Except E Word)
  escalate : H → Step S E E
  accessCaller : Step S E Unit
  refill : Step S E Unit
  cleanup : Except E Word → S → S

namespace Phases

variable (d : Phases S E H Raw A R)

/-- An access or refill error overrides even a pending escalated trap. -/
def settle (pending : Except E Word) : Step S E Word :=
  bindStep d.accessCaller fun _ => bindStep d.refill fun _ => stop pending

def deliver : Except H R → Step S E Word
  | .error h => bindStep (d.escalate h) fun e => d.settle (.error e)
  | .ok r => bindStep (d.checkReturn r) fun _ => bindStep (d.marshal r) d.settle

def invoke (raw : Raw) : Step S E Word :=
  release d.cleanup <|
  bindStep (d.enter raw) fun _ =>
  bindStep d.returnFuel fun _ =>
  bindStep d.charge fun _ =>
  bindStep (d.admit raw) fun arg =>
  bindStep (d.body arg) fun r =>
  bindStep (d.traceReturn r) fun _ =>
  bindStep (d.augment r) d.deliver

theorem refill_overrides (s t u : S) (pending : Except E Word) (e : E)
    (access : d.accessCaller s = (.ok (), t)) (failed : d.refill t = (.error e, u)) :
    d.settle pending s = (.error e, u) := by
  simp [settle, bindStep, access, failed]

theorem escalated_refill (s t u v : S) (h : H) (e : E)
    (esc : d.escalate h s = (.ok e, t)) (access : d.accessCaller t = (.ok (), u))
    (ok : d.refill u = (.ok (), v)) :
    d.deliver (.error h) s = (.error e, v) := by
  simp [deliver, settle, bindStep, stop, esc, access, ok]

theorem charge_failure (raw : Raw) (s t u v : S) (e : E)
    (enter : d.enter raw s = (.ok (), t)) (fuel : d.returnFuel t = (.ok (), u))
    (failed : d.charge u = (.error e, v)) :
    d.invoke raw s = (.error e, d.cleanup (.error e) v) := by
  simp [invoke, release, bindStep, enter, fuel, failed]

end Phases

structure Duties (π : P → M) (p : Phases P E H Raw A R) (m : Phases M E H Raw A R) : Prop where
  enter : ∀ raw, Sim π (p.enter raw) (m.enter raw)
  returnFuel : Sim π p.returnFuel m.returnFuel
  charge : Sim π p.charge m.charge
  admit : ∀ raw, Sim π (p.admit raw) (m.admit raw)
  body : ∀ a, Sim π (p.body a) (m.body a)
  traceReturn : ∀ r, Sim π (p.traceReturn r) (m.traceReturn r)
  augment : ∀ r, Sim π (p.augment r) (m.augment r)
  checkReturn : ∀ r, Sim π (p.checkReturn r) (m.checkReturn r)
  marshal : ∀ r, Sim π (p.marshal r) (m.marshal r)
  escalate : ∀ h, Sim π (p.escalate h) (m.escalate h)
  accessCaller : Sim π p.accessCaller m.accessCaller
  refill : Sim π p.refill m.refill
  cleanup : ∀ r s, π (p.cleanup r s) = m.cleanup r (π s)

namespace Duties
variable {π : P → M} {p : Phases P E H Raw A R} {m : Phases M E H Raw A R}

theorem settle (d : Duties π p m) (r : Except E Word) :
    Sim π (p.settle r) (m.settle r) :=
  d.accessCaller.bind fun _ => d.refill.bind fun _ => Sim.stop π r

theorem deliver (d : Duties π p m) (r : Except H R) :
    Sim π (p.deliver r) (m.deliver r) := by
  cases r with
  | error h => exact (d.escalate h).bind fun e => d.settle (.error e)
  | ok r => exact (d.checkReturn r).bind fun _ => (d.marshal r).bind d.settle

theorem invoke (d : Duties π p m) (raw : Raw) :
    Sim π (p.invoke raw) (m.invoke raw) := by
  apply Sim.release _ d.cleanup
  exact (d.enter raw).bind fun _ =>
    d.returnFuel.bind fun _ => d.charge.bind fun _ =>
    (d.admit raw).bind fun a => (d.body a).bind fun r =>
    (d.traceReturn r).bind fun _ => (d.augment r).bind d.deliver

end Duties

/-- A frame condition is checked even when an intermediate call failed. -/
def Preserves (observe : S → B) (step : Step S E A) : Prop :=
  ∀ s, observe (step s).2 = observe s

theorem Preserves.stop (observe : S → B) (r : Except E A) :
    Preserves observe (SorobanUniversal.stop r) := fun _ => rfl

theorem Preserves.bind {T : Type} {observe : S → T} {x : Step S E A} {f : A → Step S E B}
    (h : Preserves observe x) (k : ∀ a, Preserves observe (f a)) :
    Preserves observe (bindStep x f) := by
  intro s
  refine Eq.trans ?_ (h s)
  unfold bindStep
  cases x s with
  | mk r t => cases r with
    | error => rfl
    | ok a => exact k a t

structure FrameDuties (observe : S → B) (d : Phases S E H Raw A R) : Prop where
  enter : ∀ raw, Preserves observe (d.enter raw)
  returnFuel : Preserves observe d.returnFuel
  charge : Preserves observe d.charge
  admit : ∀ raw, Preserves observe (d.admit raw)
  body : ∀ a, Preserves observe (d.body a)
  traceReturn : ∀ r, Preserves observe (d.traceReturn r)
  augment : ∀ r, Preserves observe (d.augment r)
  checkReturn : ∀ r, Preserves observe (d.checkReturn r)
  marshal : ∀ r, Preserves observe (d.marshal r)
  escalate : ∀ h, Preserves observe (d.escalate h)
  accessCaller : Preserves observe d.accessCaller
  refill : Preserves observe d.refill
  cleanup : ∀ r s, observe (d.cleanup r s) = observe s

theorem FrameDuties.invoke {observe : S → B} {d : Phases S E H Raw A R}
    (h : FrameDuties observe d) (raw : Raw) : Preserves observe (d.invoke raw) := by
  have settle (r : Except E Word) : Preserves observe (d.settle r) :=
    h.accessCaller.bind fun _ => h.refill.bind fun _ => Preserves.stop observe r
  have deliver (r : Except H R) : Preserves observe (d.deliver r) := by
    cases r with
    | error e => exact (h.escalate e).bind fun t => settle (.error t)
    | ok a => exact (h.checkReturn a).bind fun _ => (h.marshal a).bind settle
  intro s
  unfold Phases.invoke release
  rw [h.cleanup]
  exact ((h.enter raw).bind fun _ =>
    h.returnFuel.bind fun _ => h.charge.bind fun _ =>
    (h.admit raw).bind fun a => (h.body a).bind fun r =>
    (h.traceReturn r).bind fun _ => (h.augment r).bind deliver) s

/-- Decompose successful calls without assuming that any phase succeeds. -/
theorem bind_success {x : Step S E A} {f : A → Step S E B}
    {s : S} {b : B} (h : (bindStep x f s).1 = .ok b) :
    ∃ a : A, (x s).1 = .ok a ∧ (f a (x s).2).1 = .ok b := by
  unfold bindStep at h
  cases hx : x s with
  | mk r t =>
    rw [hx] at h
    cases r with
    | error => contradiction
    | ok a => exact ⟨a, rfl, h⟩

theorem Phases.settle_success {d : Phases S E H Raw A R} {s : S}
    {r : Except E Word} {word : Word} (h : (d.settle r s).1 = .ok word) : r = .ok word := by
  obtain ⟨_, _, h⟩ := bind_success h
  obtain ⟨_, _, h⟩ := bind_success h
  exact h

/-- Each observation has its own output type. Include everything observable
outside the enumerated categories in the extension field. -/
inductive Field where
  | ledger | storage | objects | authorization | frames | borrows | rollback
  | events | diagnostics | budget | tracker | fuel | extension

structure Representation (P M : Type) where
  initial : P
  project : P → M
  shape : Field → Type
  production : P → (f : Field) → shape f
  model : M → (f : Field) → shape f
  faithful : ∀ s f, production s f = model (project s) f

structure Signature where
  moduleName : String
  exportName : String
  method : String
  arguments : List String
  result : String

abbrev Callback (S E Raw : Type) := Raw → Step S E Word

/-- Every related state is covered. Error returns have the same post-state
duties as successful calls, including preservation of outer rollback data. -/
structure Agreement (v : Representation P M) (fixed : Field → Prop)
    (sig : Signature) (lookup : Signature → Option (Callback P E Raw))
    (actual : Callback P E Raw) (model : Callback M E Raw) : Prop where
  live : Nonempty P
  registered : lookup sig = some actual
  simulates : ∀ raw, Sim v.project (actual raw) (model raw)
  result : ∀ raw s, (actual raw s).1 = (model raw (v.project s)).1
  post : ∀ raw s f, v.production (actual raw s).2 f = v.model (model raw (v.project s)).2 f
  frame : ∀ raw s f, fixed f → v.production (actual raw s).2 f = v.production s f

theorem assemble (v : Representation P M) (fixed : Field → Prop)
    (sig : Signature) (lookup : Signature → Option (Callback P E Raw))
    (actual : Callback P E Raw) (p : Phases P E H Raw A R) (m : Phases M E H Raw A R)
    (registered : lookup sig = some actual) (extracted : actual = p.invoke)
    (d : Duties v.project p m)
    (frame : ∀ f, fixed f → FrameDuties (fun s => v.model s f) m) :
    Agreement v fixed sig lookup actual m.invoke := by
  subst actual
  have post : ∀ raw s f, v.production (p.invoke raw s).2 f = v.model (m.invoke raw (v.project s)).2 f :=
    fun raw s f => by rw [← d.invoke raw s, v.faithful]
  exact ⟨⟨v.initial⟩, registered, d.invoke, fun raw s => congrArg Prod.fst (d.invoke raw s),
    post, fun raw s f hf => (post raw s f).trans <|
      ((frame f hf).invoke raw (v.project s)).trans (v.faithful s f).symm⟩

end SorobanUniversal
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Phases.refill_overrides
#emit_soroban_theorem_type SorobanUniversal.Phases.escalated_refill
#emit_soroban_theorem_type SorobanUniversal.Phases.charge_failure
#emit_soroban_theorem_type SorobanUniversal.Duties.invoke
#emit_soroban_theorem_type SorobanUniversal.FrameDuties.invoke
#emit_soroban_theorem_type SorobanUniversal.assemble
