import Handles

/-!
The modeled VM allocates one relative slot per object export. The 31-bit
index limit is a model precondition for allocation, independent of host
budget or memory. Export alone does not validate the absolute object.
-/
namespace Adm
open SorobanLean.Host SorobanLean.Host.Value

/-- Characterize the new word by its exact fields, without modular truncation. -/
theorem export_object (f g : GuestAbi.Frame) (a w : Word)
    (obj : (rawTag a).isObject = true) :
    GuestAbi.exportVal f a = .ok (w, g) ↔
      (major a).toNat % 2 = 1 ∧ f.relative.length < 2^31 ∧
      (major w).toNat = f.relative.length * 2 ∧ minor w = 0 ∧ rawTag w = rawTag a ∧
      g = {f with relative := f.relative ++ [a]} := by
  by_cases even : (major a).toNat % 2 = 0
  · simp [GuestAbi.exportVal, obj, even]
  have odd : (major a).toNat % 2 = 1 := by omega
  by_cases cap : f.relative.length < 2^31
  · have index : (BitVec.ofNat 32 (f.relative.length * 2)).toNat = f.relative.length * 2 :=
      Nat.mod_eq_of_lt (by omega)
    rw [GuestAbi.exportVal, ite_eq_left obj, ite_eq_right even, ite_eq_left cap,
      Except.ok.injEq, Prod.mk.injEq, and_iff_right odd, and_iff_right cap]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨by rw [major_packFields, index], by simp, by simp, rfl⟩
    · rintro ⟨hm, hz, ht, rfl⟩
      have major_eq : BitVec.ofNat 32 (f.relative.length * 2) = major w :=
        BitVec.eq_of_toNat_eq (index.trans hm.symm)
      rw [major_eq, ← hz, ← ht, repackFields]
      exact ⟨rfl, rfl⟩
  · simp [GuestAbi.exportVal, obj, even, cap, -Nat.reducePow]

/-- Even absolute handles fail before capacity is examined. -/
theorem export_capacity (f : GuestAbi.Frame) (a : Word)
    (obj : (rawTag a).isObject = true) :
    GuestAbi.exportVal f a = .error .unsupportedValue ↔
      (major a).toNat % 2 = 1 ∧ 2^31 ≤ f.relative.length := by
  by_cases even : (major a).toNat % 2 = 0
  · simp [GuestAbi.exportVal, obj, even]
  have odd : (major a).toNat % 2 = 1 := by omega
  by_cases cap : f.relative.length < 2^31 <;> simp [GuestAbi.exportVal, obj, odd, cap, -Nat.reducePow]
  exact Nat.le_of_not_gt cap

/-- Every exported object word passes the extracted Rust format test.
This also holds for exports whose absolute lookup will later fail. -/
theorem export_format (f g : GuestAbi.Frame) (a w : Word)
    (obj : (rawTag a).isObject = true) (ok : GuestAbi.exportVal f a = .ok (w, g)) :
    srbl_abi.good ⟨w⟩ = .ok true := by
  obtain ⟨_, _, _, hz, ht, _⟩ := (export_object f g a w obj).mp ok
  rw [correct]
  change Aeneas.Std.Result.ok (valid w) = _
  simp [valid, ht, obj, hz]

/-- An export followed by admission succeeds exactly when there is a free
relative index and the original absolute word denotes the requested value. -/
theorem export_roundtrip (f : GuestAbi.Frame) (a : Word) (v : RuntimeVal)
    (obj : (rawTag a).isObject = true) :
    (∃ w g, GuestAbi.exportVal f a = .ok (w, g) ∧ GuestAbi.admit g w = .ok v) ↔
      f.relative.length < 2^31 ∧ minor a = 0 ∧ (major a).toNat % 2 = 1 ∧
      f.objects[(major a).toNat / 2]? = some v ∧ GuestAbi.objectTag v = rawTag a := by
  rw [← absolute_lookup f a v obj]
  constructor
  · rintro ⟨w, g, ok, admitted⟩
    exact ⟨((export_object f g a w obj).mp ok).2.1, (GuestAbi.export_admit ok).symm.trans admitted⟩
  · rintro ⟨cap, checked⟩
    have odd := ((absolute_lookup f a v obj).mp checked).2.1
    let w := packFields (BitVec.ofNat 32 (f.relative.length * 2)) 0 (rawTag a)
    let g := {f with relative := f.relative ++ [a]}
    have ok : GuestAbi.exportVal f a = .ok (w, g) := by
      simp [GuestAbi.exportVal, obj, odd, cap, w, g, -Nat.reducePow]
    exact ⟨w, g, ok, (GuestAbi.export_admit ok).trans checked⟩

end Adm
#assert_module_standard_axioms
#emit_soroban_theorem_type Adm.export_object
#emit_soroban_theorem_type Adm.export_capacity
#emit_soroban_theorem_type Adm.export_format
#emit_soroban_theorem_type Adm.export_roundtrip
