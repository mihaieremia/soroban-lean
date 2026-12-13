import Joint
import Joined

namespace SorobanUniversal.Sequence.Checked
open Bridge Joined SorobanLean.Host
open srbl_Wire.soroban_env_common.num.U32Val.Insts.Soroban_env_hostVmDispatchRelativeObjectConversion

variable {S T E D : Type}

/-- Check the actual result of validation and wire conversion. These are
pure result projections. They do not prove the absence of host effects. -/
def wire (ops : Validation.Operations (State S) (Err D))
    (trap : Aeneas.Std.core.convert.From E (Err D)) (s : State S) (n : Bits) :
    {w : Word // Validation.validate ops ⟨Value.fromU32 n⟩ s = .ok (.Ok ⟨w⟩) ∧
        marshal_relative_from_self trap ⟨w⟩ s = .ok (.Ok (.I64 ⟨w⟩))} :=
  ⟨Value.fromU32 n, Validation.validated ops s n, @SequenceResult.marshal (types S (Err D)) E trap s ⟨n⟩⟩

def phases (ops : Validation.Operations (State S) (Err D))
    (trap : Aeneas.Std.core.convert.From E (Err D)) (p : Getter (State S) E (Err D)) :=
  {p with checkReturn := fun _ => stop (.ok ()),
          marshal := fun n s => (.ok (.ok (wire ops trap s n).val), s)}

def model (c : Context (State T) E (Err D)) :=
  {c with checkReturn := fun _ => stop (.ok ())}

structure Pending (π : State S → State T) (p : Getter (State S) E (Err D))
    (m : Getter (State T) E (Err D)) : Prop where
  enter : ∀ raw, Sim π (p.enter raw) (m.enter raw)
  returnFuel : Sim π p.returnFuel m.returnFuel
  charge : Sim π p.charge m.charge
  traceReturn : ∀ r, Sim π (p.traceReturn r) (m.traceReturn r)
  escalate : ∀ h, Sim π (p.escalate h) (m.escalate h)
  accessCaller : Sim π p.accessCaller m.accessCaller
  refill : Sim π p.refill m.refill
  cleanup : ∀ r s, π (p.cleanup r s) = m.cleanup r (π s)

theorem checked (ops : Validation.Operations (State S) (Err D))
    (trap : Aeneas.Std.core.convert.From E (Err D)) (p : Getter (State S) E (Err D))
    (s : State S) (n : Bits) :
    ∃ w : Word, (phases ops trap p).checkReturn n s = (.ok (), s) ∧
      (phases ops trap p).marshal n s = (.ok (.ok w), s) ∧
      Validation.validate ops ⟨Value.fromU32 n⟩ s = .ok (.Ok ⟨w⟩) ∧
      marshal_relative_from_self trap ⟨w⟩ s = .ok (.Ok (.I64 ⟨w⟩)) :=
  ⟨_, rfl, rfl, (wire ops trap s n).property⟩

theorem duties (ops : Validation.Operations (State S) (Err D))
    (trap : Aeneas.Std.core.convert.From E (Err D)) (π : S → T)
    (rp : Report S (Err D)) (rm : Report T (Err D))
    (diag : ReportSim π rp rm) (c : Context (State T) E (Err D))
    (p : Getter (State S) E (Err D))
    (pending : Pending (project π) p (context rm (normal (model c))).phases) :
    Duties (project π) (install (phases ops trap p) rp) (context rm (normal (model c))).phases :=
  Joined.duties π rp rm diag (model c) (phases ops trap p)
    ⟨pending.enter, pending.returnFuel, pending.charge, pending.traceReturn,
     (fun _ _ => rfl), (fun _ _ => rfl), pending.escalate, pending.accessCaller,
     pending.refill, pending.cleanup⟩

set_option linter.concreteInstances false in
theorem compose [C : srbl_Body.CallerModel]
    (ops : Validation.Operations (State S) (Err D))
    (convert : Aeneas.Std.core.convert.From E (Err D)) (π : S → T) (rp : Report S (Err D)) (rm : Report T (Err D))
    (diag : ReportSim π rp rm) (c : Context (State T) E (Err D))
    (p : Getter (State S) E (Err D)) (v : Representation (State S) (State T))
    (projection : v.project = project π)
    (lookup : Signature → Option (Callback (State S) E Unit))
    (actual : Callback (State S) E Unit)
    (registered : lookup signature = some actual)
    (extracted : actual = (install (phases ops convert p) rp).invoke)
    (pending : Pending (project π) p (context rm (normal (model c))).phases)
    (frame : ∀ f, fixed f → FrameDuties (fun s => v.model s f) (context rm (normal (model c))).phases)
    (enter : Preserves (context rm (normal (model c))).ledger c.enter)
    (fuel : Preserves (context rm (normal (model c))).ledger c.returnFuel)
    (charge : Preserves (context rm (normal (model c))).ledger c.charge)
    (ok : ∃ s word, (actual () s).1 = .ok word)
    (trap : ∃ s e, (actual () s).1 = .error e) :
    Agreement v fixed signature lookup actual (context rm (normal (model c))).phases.invoke ∧
    (∀ s word, (actual () s).1 = .ok word →
      ∃ li, s.ledger = some li ∧ word = Value.fromU32 li.sequence_number.bv) ∧
    (∃ s word, (actual () s).1 = .ok word) ∧ (∃ s e, (actual () s).1 = .error e) ∧
    (∀ (s : State S) (n : Bits), ∃ w : Word,
      (phases ops convert p).marshal n s = (.ok (.ok w), s) ∧
      Validation.validate ops ⟨Value.fromU32 n⟩ s = .ok (.Ok ⟨w⟩) ∧
      marshal_relative_from_self convert ⟨w⟩ s = .ok (.Ok (.I64 ⟨w⟩))) := by
  have result := Joined.compose (C := C) π rp rm diag (model c) (phases ops convert p) v
    projection lookup actual registered extracted
    ⟨pending.enter, pending.returnFuel, pending.charge, pending.traceReturn,
     (fun _ _ => rfl), (fun _ _ => rfl), pending.escalate, pending.accessCaller,
     pending.refill, pending.cleanup⟩ frame enter fuel charge ok trap
  refine ⟨result.1, result.2.1, ok, trap, ?_⟩
  intro s n
  obtain ⟨w, _, h⟩ := checked ops convert p s n
  exact ⟨w, h⟩

end SorobanUniversal.Sequence.Checked
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Checked.checked
#emit_soroban_theorem_type SorobanUniversal.Sequence.Checked.duties
#emit_soroban_theorem_type SorobanUniversal.Sequence.Checked.compose
