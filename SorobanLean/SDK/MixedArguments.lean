import SorobanLean.SDK.GuestArguments

/-! Writer arguments with immediate boolean guards and boxed records or addresses. -/
namespace SorobanLean.SDK.StorageCodecs
open SorobanLean.Host Host.GuestAbi Host.Value

inductive ArgumentLayout : List RuntimeVal → List RuntimeVal → Prop where
  | nil : ArgumentLayout [] []
  | flag (b : Bool) : ArgumentLayout vs objects → ArgumentLayout (.bool b :: vs) objects
  | boxed (key : BoxedArgument v) : ArgumentLayout vs objects →
      ArgumentLayout (v :: vs) (v :: objects)

theorem export_mixed (f : Frame) {vs objects : List RuntimeVal}
    (layout : ArgumentLayout vs objects)
    (room : f.objects.length + objects.length ≤ 2^31)
    (handles : f.relative.length + objects.length ≤ 2^31) :
    ∃ ws g, encodeVec f vs = .ok (ws, g) ∧ ws.length = vs.length ∧
      g.objects = f.objects ++ objects ∧ g.relative.length = f.relative.length + objects.length := by
  induction layout generalizing f with
  | nil => exact ⟨[], f, rfl, rfl, by simp, by simp⟩
  | flag b _ ih =>
    obtain ⟨ws, g, tail, len, go, gr⟩ := ih f room handles
    exact ⟨fromBool b :: ws, g, by simp [encodeVec, GuestAbi.encode, tail, Bind.bind, Except.bind,
      Pure.pure, Except.pure], by simp [len], go, gr⟩
  | @boxed v vs objects key _ ih =>
    simp only [List.length_cons] at room handles
    have next : ∃ w g, box f v = .ok (w, g) :=
      ⟨_, _, box_success_iff.mpr ⟨key.1, by omega, by omega, rfl, rfl⟩⟩
    obtain ⟨w, mid, step⟩ := next
    obtain ⟨_, _, _, _, frame⟩ := box_success_iff.mp step
    obtain ⟨ws, g, tail, len, go, gr⟩ := ih mid (by simp [frame]; omega) (by simp [frame]; omega)
    exact ⟨w :: ws, g, by simp [encodeVec, key.2, step, tail, Bind.bind, Except.bind, Pure.pure, Except.pure],
      by simp [len], by simp [go, frame], by simp [gr, frame]; omega⟩

theorem export_mixed_full (f : Frame) {vs objects : List RuntimeVal}
    (layout : ArgumentLayout vs objects) (nonempty : objects ≠ [])
    (full : 2^31 < f.objects.length + objects.length ∨ 2^31 < f.relative.length + objects.length) :
    encodeVec f vs = .error .unsupportedValue := by
  induction layout generalizing f with
  | nil => contradiction
  | flag b _ ih =>
    simp [encodeVec, GuestAbi.encode, ih f nonempty full, Bind.bind, Except.bind]
  | @boxed v vs objects key _ ih =>
    simp only [List.length_cons] at full
    by_cases limit : 2^31 ≤ f.objects.length ∨ 2^31 ≤ f.relative.length
    · have fail := export_arguments_full f [v] (by simpa using key) (by simp) (by simp; omega)
      cases h : GuestAbi.encode f v with
      | error e =>
        simp [encodeVec, h, Bind.bind, Except.bind] at fail
        simp [encodeVec, h, fail, Bind.bind, Except.bind]
      | ok pair =>
        obtain ⟨w, g⟩ := pair
        simp [encodeVec, h, Bind.bind, Except.bind, Pure.pure, Except.pure] at fail
    have next : ∃ w g, box f v = .ok (w, g) :=
      ⟨_, _, box_success_iff.mpr ⟨key.1, by omega, by omega, rfl, rfl⟩⟩
    obtain ⟨w, mid, step⟩ := next
    obtain ⟨_, _, _, _, frame⟩ := box_success_iff.mp step
    have rest := ih mid (by intro h; rw [h, List.length_nil] at full; omega) (by simp [frame]; omega)
    simp [encodeVec, key.2, step, rest, Bind.bind, Except.bind]

end SorobanLean.SDK.StorageCodecs
#assert_module_standard_axioms
