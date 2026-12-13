import Check

namespace Adm
open SorobanLean.Host SorobanLean.Host.Value

/-- An absolute object resolves exactly at the odd handle's object index. -/
theorem absolute_lookup (f : GuestAbi.Frame) (a : Word) (v : RuntimeVal)
    (obj : (rawTag a).isObject = true) :
    GuestAbi.check f a = .ok v ↔
      minor a = 0 ∧ (major a).toNat % 2 = 1 ∧
      f.objects[(major a).toNat / 2]? = some v ∧ GuestAbi.objectTag v = rawTag a := by
  by_cases hm : minor a = 0#24
  · by_cases hp : (major a).toNat % 2 = 0
    · simp [GuestAbi.check, obj, hm, hp]
    have odd : (major a).toNat % 2 = 1 := by omega
    cases h : f.objects[(major a).toNat / 2]? with
    | none => simp [GuestAbi.check, obj, hm, odd, h]
    | some u =>
      by_cases eq : u = v
      · subst u
        simp [GuestAbi.check, obj, hm, odd, h]
      · simp [GuestAbi.check, obj, hm, odd, h, eq]
        split <;> simp [eq]
  · simp [GuestAbi.check, obj, hm]

/-- Relative and absolute words are checked independently, even in malformed frames.
Each successful optional lookup witnesses that its index is in bounds. -/
theorem object_lookup (f : GuestAbi.Frame) (w : Word) (v : RuntimeVal)
    (obj : (rawTag w).isObject = true) :
    GuestAbi.admit f w = .ok v ↔
      minor w = 0 ∧ (major w).toNat % 2 = 0 ∧
      ∃ a : Word, f.relative[(major w).toNat / 2]? = some a ∧ rawTag a = rawTag w ∧
        minor a = 0 ∧ (major a).toNat % 2 = 1 ∧
        f.objects[(major a).toNat / 2]? = some v ∧ GuestAbi.objectTag v = rawTag a := by
  by_cases hm : minor w = 0#24
  · by_cases hp : (major w).toNat % 2 = 0
    · cases h : f.relative[(major w).toNat / 2]? with
      | none => simp [GuestAbi.admit, GuestAbi.translate, obj, hm, hp, h, Bind.bind, Except.bind]
      | some a =>
        by_cases ht : rawTag a = rawTag w
        · have ha : (rawTag a).isObject = true := ht.symm ▸ obj
          simp [GuestAbi.admit, GuestAbi.translate, obj, hm, hp, h, ht, Bind.bind, Except.bind,
            absolute_lookup f a v ha]
        · simp [GuestAbi.admit, GuestAbi.translate, obj, hm, hp, h, ht, Bind.bind, Except.bind]
    · simp [GuestAbi.admit, GuestAbi.translate, obj, hm, hp, Bind.bind, Except.bind]
  · simp [GuestAbi.admit, obj, hm]

/-- Extracted Rust format acceptance supplies the relative word's minor check.
The remaining conditions concern the modeled frame and absolute word. -/
theorem extracted_object_lookup (f : GuestAbi.Frame) (x : Aeneas.Std.U64) (v : RuntimeVal)
    (obj : (rawTag x.bv).isObject = true) :
    GuestAbi.admit f x.bv = .ok v ↔
      srbl_abi.good x = .ok true ∧ (major x.bv).toNat % 2 = 0 ∧
      ∃ a : Word, f.relative[(major x.bv).toNat / 2]? = some a ∧ rawTag a = rawTag x.bv ∧
        minor a = 0 ∧ (major a).toNat % 2 = 1 ∧
        f.objects[(major a).toNat / 2]? = some v ∧ GuestAbi.objectTag v = rawTag a := by
  rw [object_lookup f x.bv v obj, correct]
  simp [valid, obj]

end Adm
#assert_module_standard_axioms
#emit_soroban_theorem_type Adm.absolute_lookup
#emit_soroban_theorem_type Adm.object_lookup
#emit_soroban_theorem_type Adm.extracted_object_lookup
