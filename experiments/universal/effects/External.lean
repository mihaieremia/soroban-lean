import Writes

namespace SorobanUniversal.Sequence.Writes
open LiveSchedule Dataflow Joined TraceCells Represented Correspondence
variable {S H D A E : Type}

def lift (step : W H S → A × W H S) (m : M H S) :=
  let out := step (project m)
  (out.1, restore m out.2)

theorem lifted (step : W H S → A × W H S)
    (same : ∀ s, fixed (step s).2 = fixed s) (m : M H S) :
    ((lift step m).1, project (lift step m).2) = step (project m) := by
  have hold := same (project m)
  exact Prod.ext rfl (read_after_restore m _ ⟨congrArg Prod.fst hold, congrArg (fun z => z.2.1) hold⟩)

def onMachine (site : Traced.Site (W H S) E A) : Traced.Site (M H S) E A where
  disable m := site.disable (project m)
  hook m := site.hook (project m)
  event m e := restore m (site.event (project m) e)
  call a := lift (site.call a)

theorem onMachine_sim (call : A → Step (W H S) E Unit)
    (holds : ∀ a s, fixed (call a s).2 = fixed s) :
    Traced.SiteSim project (onMachine (site call)) (site call) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun m e => read_after_restore m _ ⟨rfl, rfl⟩,
    fun a => lifted _ (holds a)⟩

variable (f : Effects H S D)

def reporter : Reporter (Cells H × S) D := fun action w =>
  let out := (inputs f).inputs.report action w
  (out.1, get out.2)

theorem adapted : adapt (reporter f) = (inputs f).inputs.report := by
  funext action w
  simp only [adapt, reporter, Dependencies.inputs, inputs, Escalation.report, Escalation.construct, effect]
  rfl

/-- Cleanup here is the effect on the typed state inside the retain/release bracket. -/
def external (finish : Except (Delivery.Trap D) Word → W H S → W H S) : External H S D where
  report := reporter f
  sites := ⟨onMachine (hooks (callbacks f)).sites.entry, onMachine (hooks (callbacks f)).sites.ret⟩
  chargeError phase err := lift (Dataflow.convert (inputs f).inputs phase err)
  escalate bits := lift ((inputs f).inputs.raise bits)
  cleanup r m := restore m (finish r (project m))

theorem related (p : Getter (W H S) (Delivery.Trap D) (Err D))
    (clean : ∀ r w, fixed (p.cleanup r w) = fixed w) :
    Correspondence.Related (external f p.cleanup) (inputs f) p where
  report := adapted f
  entry := onMachine_sim (fun _ : Unit => helper (callbacks f) none) (fun _ => helper_preserves f none)
  ret := onMachine_sim (fun r => helper (callbacks f) (some r)) (fun r => helper_preserves f (some r))
  chargeError phase err := lifted _ (fun _ => rfl)
  escalate bits := lifted _ (raise_preserves f bits)
  cleanup r m := read_after_restore _ _ ⟨congrArg Prod.fst (clean r (project m)),
    congrArg (fun z => z.2.1) (clean r (project m))⟩

end SorobanUniversal.Sequence.Writes
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Writes.lifted
#emit_soroban_theorem_type SorobanUniversal.Sequence.Writes.onMachine_sim
#emit_soroban_theorem_type SorobanUniversal.Sequence.Writes.adapted
#emit_soroban_theorem_type SorobanUniversal.Sequence.Writes.related
