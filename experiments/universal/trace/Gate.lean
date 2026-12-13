import ExtractedTrace

namespace TraceFlow

theorem decision (d h : Read) :
    run d h extracted = some (decide (d ≠ .yes ∧ h = .yes), events d h) := by
  cases d <;> cases h <;> rfl

theorem gate {S E : Type} (d h : Read) (applyEvent : S → Event → S)
    (callback : S → S × Except E Unit) (s : S) :
    invoke extracted d h applyEvent callback s =
      let t := (events d h).foldl applyEvent s
      some (if d ≠ .yes ∧ h = .yes then callback t else (t, .ok ())) := by
  simp [invoke, decision]

end TraceFlow
#assert_module_standard_axioms
#emit_soroban_theorem_type TraceFlow.decision
#emit_soroban_theorem_type TraceFlow.gate
