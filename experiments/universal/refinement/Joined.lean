import BodyBridge
import FailureFacts

/-!
The x.3 composition specializes the body simulation with the checked borrow
schedule and extracted getter. The phases outside the body remain obligations.
-/
namespace SorobanUniversal.Sequence.Joined
open Bridge SorobanLean.Host srbl_host30
set_option linter.concreteInstances false

variable {P M S T H E D : Type}

/-- Retain the remaining phases explicitly so that proving the getter body
cannot silently remove a trace, state, rollback or metering obligation. -/
structure Remaining (π : P → M) (p : Getter P E H) (m : Getter M E H) : Prop where
  enter : ∀ raw, Sim π (p.enter raw) (m.enter raw)
  returnFuel : Sim π p.returnFuel m.returnFuel
  charge : Sim π p.charge m.charge
  traceReturn : ∀ r, Sim π (p.traceReturn r) (m.traceReturn r)
  checkReturn : ∀ r, Sim π (p.checkReturn r) (m.checkReturn r)
  marshal : ∀ r, Sim π (p.marshal r) (m.marshal r)
  escalate : ∀ h, Sim π (p.escalate h) (m.escalate h)
  accessCaller : Sim π p.accessCaller m.accessCaller
  refill : Sim π p.refill m.refill
  cleanup : ∀ r s, π (p.cleanup r s) = m.cleanup r (π s)

abbrev Err (D : Type) := srbl_failure.soroban_env_host.host.error.HostError D

/-- An exact normal form for the extracted default-feature augmentation.
This step is pure for the supplied Host and DebugInfo types. -/
def augmented (s : State S) (r : Except (Err D) Bits) :
    {out : Except (Err D) Bits // srbl_failure.augment s (packed r) = .ok (packed out)} :=
  ⟨r, Failure.augment_identity s (packed r)⟩

def normal (c : Context (State T) E (Err D)) : Context (State T) E (Err D) :=
  {c with augmentError := fun e s => (e, s)}

def install (p : Getter (State S) E (Err D)) (rp : Report S (Err D)) : Getter (State S) E (Err D) :=
  {p with
    admit := fun _ => stop (.ok ())
    body := fun _ => phase rp
    augment := fun r s => (.ok (augmented s r).val, s)}

theorem exact_augmentation (p : Getter (State S) E (Err D)) (rp : Report S (Err D))
    (s : State S) (r : Except (Err D) Bits) :
    ∃ out, (install p rp).augment r s = (.ok out, s) ∧
      srbl_failure.augment s (packed r) = .ok (packed out) :=
  ⟨_, rfl, (augmented s r).property⟩

theorem duties (π : S → T) (rp : Report S (Err D)) (rm : Report T (Err D))
    (diag : ReportSim π rp rm) (c : Context (State T) E (Err D))
    (p : Getter (State S) E (Err D))
    (pending : Remaining (project π) p (context rm (normal c)).phases) :
    Duties (project π) (install p rp) (context rm (normal c)).phases :=
  ⟨pending.enter, pending.returnFuel, pending.charge, fun _ => Sim.stop _ _,
   fun _ => projected_simulation π rp rm diag (normal c), pending.traceReturn,
   (by intro r s; cases r <;> rfl), pending.checkReturn, pending.marshal, pending.escalate,
   pending.accessCaller, pending.refill, pending.cleanup⟩

/-- All possible body-entry states, not only those where the read succeeds.
The model sees the same typed result and projected post-state. The extracted
implementation sees the exact packed word or host error, with caller restored. -/
theorem body [C : CallerModel] (π : S → T) (rp : Report S (Err D)) (rm : Report T (Err D))
    (diag : ReportSim π rp rm) (c : Context (State T) E (Err D))
    (p : Getter (State S) E (Err D)) (s : State S) (caller : Option C.value) :
    ∃ r : Except (Err D) Bits,
      (install p rp).body () s = (.ok r, (read rp s).2) ∧
      (context rm (normal c)).body (project π s) = (.ok r, project π (read rp s).2) ∧
      @srbl_host30.getter C (types S (Err D))
        (@HostGetter.access (types S (Err D)) (fun t => (read rp t).1)) s caller =
          .ok (packed r, caller, fun next => next) := by
  obtain ⟨r, model, extracted⟩ := getter_projected π rp rm diag (normal c) s caller
  refine ⟨r, ?_, model, extracted⟩
  have sim := projected_simulation π rp rm diag (normal c) s
  change ((phase rp s : Except E (Except (Err D) Bits) × State S).1, _) =
    (context rm (normal c)).body (project π s) at sim
  rw [model] at sim
  have hx := congrArg Prod.fst sim
  exact Prod.ext hx rfl

/-- This is still a conditional composition. In particular, registration,
the actual callback schedule, and all external phase simulations are explicit
inputs. The sequence and its exact U32 word are tied to the entry frame. -/
theorem compose [C : CallerModel] (π : S → T) (rp : Report S (Err D)) (rm : Report T (Err D))
    (diag : ReportSim π rp rm) (c : Context (State T) E (Err D))
    (p : Getter (State S) E (Err D)) (v : Representation (State S) (State T))
    (projection : v.project = project π)
    (lookup : Signature → Option (Callback (State S) E Unit))
    (actual : Callback (State S) E Unit)
    (registered : lookup signature = some actual)
    (extracted : actual = (install p rp).invoke)
    (pending : Remaining (project π) p (context rm (normal c)).phases)
    (frame : ∀ f, fixed f → FrameDuties (fun s => v.model s f) (context rm (normal c)).phases)
    (enter : Preserves (context rm (normal c)).ledger c.enter)
    (fuel : Preserves (context rm (normal c)).ledger c.returnFuel)
    (charge : Preserves (context rm (normal c)).ledger c.charge)
    (ok : ∃ s word, (actual () s).1 = .ok word)
    (trap : ∃ s e, (actual () s).1 = .error e) :
    Agreement v fixed signature lookup actual (context rm (normal c)).phases.invoke ∧
    (∀ s word, (actual () s).1 = .ok word →
      ∃ li, s.ledger = some li ∧ word = Value.fromU32 li.sequence_number.bv) ∧
    (∃ s word, (actual () s).1 = .ok word) ∧ (∃ s e, (actual () s).1 = .error e) ∧
    (∀ (s : State S) (r : Except (Err D) Bits), ∃ out,
      (install p rp).augment r s = (.ok out, s) ∧
      srbl_failure.augment s (packed r) = .ok (packed out)) ∧
    (∀ (s : State S) (caller : Option C.value), ∃ r : Except (Err D) Bits,
      (install p rp).body () s = (.ok r, (read rp s).2) ∧
      (context rm (normal c)).body (project π s) = (.ok r, project π (read rp s).2) ∧
      @srbl_host30.getter C (types S (Err D))
        (@HostGetter.access (types S (Err D)) (fun t => (read rp t).1)) s caller =
          .ok (packed r, caller, fun next => next)) := by
  have d := duties π rp rm diag c p pending
  rw [← projection] at d
  obtain ⟨agreement, returns, succ, fail⟩ := Sequence.compose v lookup actual
    (install p rp) (context rm (normal c)) registered extracted d frame enter fuel charge ok trap
  refine ⟨agreement, ?_, succ, fail, exact_augmentation p rp, body π rp rm diag c p⟩
  intro s word h
  obtain ⟨n, got, encoded⟩ := returns s word h
  rw [projection] at got
  change LedgerContext.getLedgerSequence (s.ledger.map info) = .ok n at got
  cases ledger : s.ledger with
  | none => simp [ledger, LedgerContext.getLedgerSequence] at got
  | some li =>
    simp [ledger, LedgerContext.getLedgerSequence, info] at got
    exact ⟨li, rfl, by rw [got, encoded]⟩

end SorobanUniversal.Sequence.Joined
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Joined.exact_augmentation
#emit_soroban_theorem_type SorobanUniversal.Sequence.Joined.duties
#emit_soroban_theorem_type SorobanUniversal.Sequence.Joined.body
#emit_soroban_theorem_type SorobanUniversal.Sequence.Joined.compose
