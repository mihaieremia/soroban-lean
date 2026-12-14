import SorobanLean.SDK.FieldFrame

/-! Export of heterogeneous boxed contract arguments into one guest frame. -/
namespace SorobanLean.SDK.StorageCodecs
open SorobanLean.Host Host.GuestAbi Host.Value

theorem admitWords_cons {f : Frame} {w : Word} {ws : List Word}
    {v : RuntimeVal} {vs : List RuntimeVal}
    (ok : admitWords f (w :: ws) = .ok (v :: vs)) :
    admit f w = .ok v ∧ admitWords f ws = .ok vs := by
  cases head : admit f w <;> cases tail : admitWords f ws <;>
    simp [admitWords, head, tail, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok <;>
    simp_all

theorem ValCodec.fromGuest_admitted (c : ValCodec α) (x : α) {f : Frame} {w : Word}
    (ok : admit f w = .ok (c.encode x)) : c.fromGuest f w = .ok x := by
  rw [fromGuest, ok]
  exact c.roundtrip x

def BoxedArgument (v : RuntimeVal) : Prop :=
  (objectTag v).isObject = true ∧ ∀ f, GuestAbi.encode f v = box f v

theorem address_boxed (a : StellarAsset.Address) : BoxedArgument (ValCodec.address.encode a) := by
  cases a <;> exact ⟨rfl, fun _ => rfl⟩

theorem map_boxed (entries : List (RuntimeVal × RuntimeVal)) : BoxedArgument (.map entries) :=
  ⟨rfl, fun _ => rfl⟩

theorem export_arguments (f : Frame) (vs : List RuntimeVal)
    (boxed : ∀ v ∈ vs, BoxedArgument v)
    (objects : f.objects.length + vs.length ≤ 2^31)
    (relative : f.relative.length + vs.length ≤ 2^31) :
    ∃ ws g, encodeVec f vs = .ok (ws, g) ∧ ws.length = vs.length ∧
      g.objects = f.objects ++ vs ∧ g.relative.length = f.relative.length + vs.length := by
  induction vs generalizing f with
  | nil => exact ⟨[], f, rfl, rfl, by simp, by simp⟩
  | cons v vs ih =>
    obtain ⟨tag, eq⟩ := boxed v (by simp)
    simp only [List.length_cons] at objects relative
    have next : ∃ w g, box f v = .ok (w, g) := by
      exact ⟨_, _, box_success_iff.mpr ⟨tag, by omega, by omega, rfl, rfl⟩⟩
    obtain ⟨w, mid, step⟩ := next
    obtain ⟨_, _, _, _, frame⟩ := box_success_iff.mp step
    have mo : mid.objects = f.objects ++ [v] := by rw [frame]
    have mr : mid.relative.length = f.relative.length + 1 := by simp [frame]
    obtain ⟨ws, g, tail, len, go, gr⟩ := ih mid (fun x mem => boxed x (by simp [mem]))
      (by rw [mo, List.length_append]; simp; omega) (by omega)
    exact ⟨w :: ws, g, by simp [encodeVec, eq, step, tail, Bind.bind, Except.bind, Pure.pure, Except.pure],
      by simp [len], by simp [go, mo], by rw [List.length_cons]; omega⟩

private theorem box_full (f : Frame) (v : RuntimeVal) (tag : (objectTag v).isObject = true)
    (full : 2^31 ≤ f.objects.length ∨ 2^31 ≤ f.relative.length) :
    box f v = .error .unsupportedValue := by
  by_cases size : f.objects.length < 2^31
  · have limit : ¬ f.relative.length < 2^31 := by omega
    have n : (BitVec.ofNat 32 (f.objects.length * 2 + 1)).toNat = f.objects.length * 2 + 1 :=
      Nat.mod_eq_of_lt (by omega)
    simp [box, exportVal, tag, size, n, limit]
  · simp [box, size]

theorem export_arguments_full (f : Frame) (vs : List RuntimeVal)
    (boxed : ∀ v ∈ vs, BoxedArgument v) (nonempty : vs ≠ [])
    (full : 2^31 < f.objects.length + vs.length ∨ 2^31 < f.relative.length + vs.length) :
    encodeVec f vs = .error .unsupportedValue := by
  induction vs generalizing f with
  | nil => contradiction
  | cons v vs ih =>
    obtain ⟨tag, eq⟩ := boxed v (by simp)
    simp only [List.length_cons] at full
    by_cases limit : 2^31 ≤ f.objects.length ∨ 2^31 ≤ f.relative.length
    · simp [encodeVec, eq, box_full f v tag limit, Bind.bind, Except.bind]
    have next : ∃ w g, box f v = .ok (w, g) := by
      exact ⟨_, _, box_success_iff.mpr ⟨tag, by omega, by omega, rfl, rfl⟩⟩
    obtain ⟨w, mid, step⟩ := next
    obtain ⟨_, _, _, _, frame⟩ := box_success_iff.mp step
    have rest := ih mid (fun x mem => boxed x (by simp [mem]))
      (by intro h; rw [h, List.length_nil] at full; omega) (by simp [frame]; omega)
    simp [encodeVec, eq, step, rest, Bind.bind, Except.bind]

end SorobanLean.SDK.StorageCodecs
#assert_module_standard_axioms
