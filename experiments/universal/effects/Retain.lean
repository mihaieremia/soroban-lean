import External

namespace SorobanUniversal.Sequence.Writes
open LiveSchedule Dataflow Joined TraceCells Represented Correspondence
variable {S H D A E : Type}

theorem restore_identity (s : M H S) (w : W H S) :
    identityOf (restore s w) = identityOf s := by
  simp [identityOf, root, ptr, host, restore, replaceHost, CallerFuel.put]

theorem trace_identity (site : Traced.Site (W H S) E A) (a : A) :
    Preserves identityOf (Traced.step (onMachine site) a) := by
  intro m
  have fold (es : List TraceFlow.Event) (s : M H S) :
      identityOf (es.foldl (onMachine site).event s) = identityOf s := by
    induction es generalizing s with
    | nil => rfl
    | cons e es ih =>
      rw [List.foldl_cons, ih]
      exact restore_identity _ _
  unfold Traced.step
  dsimp only
  split
  · exact (restore_identity _ _).trans (fold _ m)
  · exact fold _ m

variable (f : Effects H S D) (p : Getter (W H S) (Delivery.Trap D) (Err D))
    [L : srbl_loan.Errors] [F : @srbl_loan.Factory L]
    (check : Validation.Operations (W H S) (Err D))
    (trap : Aeneas.Std.core.convert.From (Delivery.Trap D) (Err D))
    (clean : ∀ r w, fixed (p.cleanup r w) = fixed w)

include check trap clean

theorem retained (s : M H S) (live : Live s) (room : s.hostStrong (root s) ≠ 0xffffffffffffffff) :
    let ptr := root s
    let count := s.hostStrong ptr
    ∃ n, retain count = some n ∧
      let out := machine (external f p.cleanup) (putCount s ptr n)
      let final := putCount out.2 ptr count
      releaseFast (out.2.hostStrong ptr) = some count ∧
      final.hostStrong ptr = count ∧
      (out.1, project final) = runtime (inputs f) (fuelCaller s .settlement) p.cleanup (project s) :=
  balanced_dispatch check trap (external f p.cleanup) (inputs f) p (related f p clean) s live room
    (trace_identity _) (trace_identity _) (fun _ _ _ => restore_identity _ _)
    (fun _ _ => restore_identity _ _) (fun _ _ => restore_identity _ _)

end SorobanUniversal.Sequence.Writes
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Writes.restore_identity
#emit_soroban_theorem_type SorobanUniversal.Sequence.Writes.trace_identity
#emit_soroban_theorem_type SorobanUniversal.Sequence.Writes.retained
