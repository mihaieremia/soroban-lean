import SorobanLean.SDK.PrimitiveCodecs

/-! Address marshalling through an explicit host object and relative handle table.
These laws concern the GuestAbi model. Budget, allocation failure outside the
two handle limits, and production memory are independent obligations. -/
namespace SorobanLean.Host.GuestAbi
open Value

theorem Extends.admit {f g : Frame} {w : Word} {v : RuntimeVal}
    (ext : Extends f g) (ok : GuestAbi.admit f w = .ok v) : GuestAbi.admit g w = .ok v := by
  unfold GuestAbi.admit at *
  split at ok
  · contradiction
  next hg =>
    simp only [hg, Bool.false_eq_true, ↓reduceIte]
    cases tr : GuestAbi.translate f w with
    | error e => simp [tr, Bind.bind, Except.bind] at ok
    | ok a =>
      simp only [tr, Bind.bind, Except.bind] at ok
      simp only [ext.translate tr, Bind.bind, Except.bind, ext.check ok]

theorem box_success_iff {f g : Frame} {w : Word} {v : RuntimeVal} :
    box f v = .ok (w, g) ↔
      (objectTag v).isObject = true ∧ f.objects.length < 2^31 ∧ f.relative.length < 2^31 ∧
      w = packFields (BitVec.ofNat 32 (f.relative.length * 2)) 0 (objectTag v) ∧
      g = ⟨f.objects ++ [v], f.relative ++
        [packFields (BitVec.ofNat 32 (f.objects.length * 2 + 1)) 0 (objectTag v)]⟩ := by
  by_cases tag : (objectTag v).isObject = true
  · by_cases size : f.objects.length < 2^31
    · have n : (BitVec.ofNat 32 (f.objects.length * 2 + 1)).toNat = f.objects.length * 2 + 1 :=
        Nat.mod_eq_of_lt (by omega)
      by_cases rel : f.relative.length < 2^31 <;>
        simp [box, exportVal, tag, size, n, rel, eq_comm]
    · simp [box, tag, size]
  · simp [box, tag]

theorem translate_tag {f : Frame} {w a : Word} (ok : translate f w = .ok a) :
    rawTag a = rawTag w := by
  unfold translate at ok
  split at ok
  · split at ok
    · split at ok
      · split at ok
        · cases ok; assumption
        · contradiction
      · contradiction
    · contradiction
  · cases ok; rfl

theorem address_tag {f : Frame} {w : Word} {a : StellarAsset.Address}
    (ok : admit f w = .ok a.value) : rawTag w = 77 := by
  unfold admit at ok
  split at ok
  · contradiction
  cases tr : GuestAbi.translate f w with
  | error e => simp [tr, Bind.bind, Except.bind] at ok
  | ok x =>
    simp only [tr, Bind.bind, Except.bind] at ok
    rw [← translate_tag tr]
    unfold check at ok
    split at ok
    · split at ok
      · contradiction
      split at ok
      · contradiction
      split at ok
      · split at ok
        next h =>
          cases ok
          rw [← h]
          cases a <;> rfl
        · contradiction
      · contradiction
    · cases a <;> simp only [StellarAsset.Address.value, immediate] at ok <;>
        split at ok <;> simp [Except.map] at ok <;> split at ok <;> simp at ok

end SorobanLean.Host.GuestAbi
#assert_module_standard_axioms
