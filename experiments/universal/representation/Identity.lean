import Binding

namespace SorobanUniversal.Sequence.Represented
open LiveSchedule Joined Delivery Metered
variable {S D : Type}

def identityOf (s : Machine S) :=
  (root s, ptr s, s.hostStrong (root s), s.budgetStrong (host s).budget)

theorem meter_identity {E : Type} (x : Conversion S E)
    (diag : ∀ phase e s, identityOf (x phase e s).2 = identityOf s)
    (p : Phase) : Preserves identityOf (measure x p) := by
  intro s
  unfold measure
  dsimp only
  split
  · rfl
  · exact diag _ _ _

variable [L : srbl_loan.Errors] [F : @srbl_loan.Factory L]
set_option linter.concreteInstances false

theorem allocation_frame
    (rp : Reporter S D) (x : Traced.Sites (Machine S) (Trap D) D)
    (cx : Conversion S (Trap D)) (rx : Raise (Machine S) D)
    (finish : Except (Trap D) Word → Machine S → Machine S)
    (entry : ∀ a, Preserves identityOf (Traced.step x.entry a))
    (ret : ∀ a, Preserves identityOf (Traced.step x.ret a))
    (convert : ∀ phase e s, identityOf (cx phase e s).2 = identityOf s)
    (raise : ∀ bits s, identityOf (rx bits s).2 = identityOf s)
    (cleanup : ∀ r s, identityOf (finish r s) = identityOf s) :
    Preserves identityOf ((callback rp x cx rx finish).invoke ()) := by
  apply FrameDuties.invoke
  refine ⟨entry, meter_identity cx convert _, meter_identity cx convert _,
    fun _ _ => rfl, ?_, ret, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun h s => raise h.error s, fun _ => rfl, meter_identity cx convert _, cleanup⟩
  intro _ s
  obtain ⟨hr, hp, _⟩ := getter_frame rp s
  have hb : (host (getter rp s).2).budget = (host s).budget := by
    change (host (restore s _)).budget = _
    simp [restore, replaceHost, host, root, CallerFuel.put]
  change identityOf (getter rp s).2 = _
  unfold identityOf
  rw [hr, hp, hb]
  rfl

end SorobanUniversal.Sequence.Represented
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Represented.meter_identity
#emit_soroban_theorem_type SorobanUniversal.Sequence.Represented.allocation_frame
