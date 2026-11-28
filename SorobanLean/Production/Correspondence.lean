namespace SorobanLean.Production

/-- The release coordinates shared by the native execution and model. -/
structure Release where
  protocol : Nat
  hostRevision : String
  wasmi : String
  wasmparser : String

/-- A reviewed binding fixes the input and native start-state domains for one
inventory row. The relations include successful and failed execution and use
the same observation type for return values, traps and other observable effects.
The initial relation projects native starting states into the model, and the
final relation preserves correspondence for subsequent operations. -/
structure Binding (_release : Release) (_target : String) where
  Input : Type
  NativeState : Type
  ModelState : Type
  Observation : Type
  initial : Input → NativeState → ModelState → Prop
  native : Input → NativeState → Observation → NativeState → Prop
  model : Input → ModelState → Observation → ModelState → Prop
  final : NativeState → ModelState → Prop

/-- Check every input and native start state in the reviewed domains. The
initial projection is total and each related start produces native evidence.
Both directions match observations and relate the resulting states. -/
def Corresponds {release target} (binding : Binding release target) : Prop :=
  Nonempty (binding.Input × binding.NativeState) ∧
  (∀ input nativeStart, ∃ modelStart, binding.initial input nativeStart modelStart) ∧
  ∀ input nativeStart modelStart, binding.initial input nativeStart modelStart →
    (∃ observation nativeEnd, binding.native input nativeStart observation nativeEnd) ∧
    (∀ observation nativeEnd, binding.native input nativeStart observation nativeEnd →
      ∃ modelEnd, binding.model input modelStart observation modelEnd ∧ binding.final nativeEnd modelEnd) ∧
    (∀ observation modelEnd, binding.model input modelStart observation modelEnd →
      ∃ nativeEnd, binding.native input nativeStart observation nativeEnd ∧ binding.final nativeEnd modelEnd)

/-- Package executable native and model semantics with one state projection. -/
def Binding.functional {Input NativeState ModelState Observation : Type}
    (release : Release) (target : String) (project : NativeState → ModelState)
    (runNative : Input → NativeState → Observation × NativeState)
    (runModel : Input → ModelState → Observation × ModelState) : Binding release target where
  Input := Input
  NativeState := NativeState
  ModelState := ModelState
  Observation := Observation
  initial := fun _ native modeled => modeled = project native
  native := fun input before observed after => runNative input before = (observed, after)
  model := fun input before observed after => runModel input before = (observed, after)
  final := fun native modeled => modeled = project native

/-- Deterministic bindings can discharge the common relation by proving one
pointwise equality of results and projected successor states. -/
theorem functional_corresponds_iff (release : Release) (target : String) (project : NativeState → ModelState)
    (runNative : Input → NativeState → Observation × NativeState)
    (runModel : Input → ModelState → Observation × ModelState) :
    Corresponds (.functional release target project runNative runModel) ↔
      Nonempty (Input × NativeState) ∧
      ∀ input native, runModel input (project native) =
        ((runNative input native).1, project (runNative input native).2) := by
  simp only [Corresponds, Binding.functional]
  constructor
  · intro proof
    refine ⟨proof.1, fun input native => ?_⟩
    obtain ⟨final, observed, projected⟩ := (proof.2.2 input native (project native) rfl).2.1
      (runNative input native).1 (runNative input native).2 (by cases runNative input native; rfl)
    exact observed.trans (congrArg (Prod.mk (runNative input native).1) projected)
  · rintro ⟨inhabited, execution⟩
    refine ⟨inhabited, fun _ native => ⟨project native, rfl⟩, ?_⟩
    rintro input native _ rfl
    rcases nativeStep : runNative input native with ⟨result, nativeEnd⟩
    have modelStep := execution input native
    rw [nativeStep] at modelStep
    refine ⟨⟨result, nativeEnd, rfl⟩, ?_, ?_⟩
    · intro observed after equality
      cases equality
      exact ⟨project nativeEnd, modelStep, rfl⟩
    · intro observed after equality
      rw [modelStep] at equality
      cases equality
      exact ⟨nativeEnd, rfl, rfl⟩

end SorobanLean.Production
