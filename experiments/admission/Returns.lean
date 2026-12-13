import Check
import SorobanLean.Wasm.Composition

namespace Adm.Returns
open SorobanLean.Host SorobanLean.Wasm.CheckedArithmetic SorobanLean.Wasm.Composition

theorem fields (x : U32) :
    Value.rawTag (encode x) = 4 ∧ Value.minor (encode x) = 0 ∧ Value.major (encode x) = x := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [Value.rawTag, encode, hi, show i < 32 by omega,
      show i < 64 by omega]
    rfl
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [Value.minor, Value.body, encode, hi,
      show 8 + i < 32 by omega, show i < 56 by omega]
    rw [← BitVec.getLsbD_ushiftRight]
    simp
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [Value.major, Value.body, encode, hi,
      show 24 + i < 56 by omega, show 8 + (24 + i) < 64 by omega,
      show ¬ 8 + (24 + i) < 32 by omega, show 8 + (24 + i) - 32 = i by omega]
    change (4#64).getLsbD (8 + (24 + i)) = true → _
    rw [← BitVec.getLsbD_ushiftRight]
    simp

def accepted (f : GuestAbi.Frame) (v : U32) : Prop :=
  srbl_abi.good ⟨encode v⟩ = .ok true ∧ GuestAbi.admit f (encode v) = .ok (.u32 v)

theorem canonical (f : GuestAbi.Frame) (v : U32) : accepted f v := by
  obtain ⟨ht,hm,hv⟩ := fields v
  have obj : (Value.rawTag (encode v)).isObject = false := by rw [ht]; rfl
  have dec : GuestAbi.immediate (encode v) = .ok (.u32 v) := by
    unfold GuestAbi.immediate
    rw [ht]
    change (if Value.minor (encode v) = 0 then Except.ok (RuntimeVal.u32 (Value.major (encode v)))
      else Except.error HostError.invalidValue) = _
    rw [hm, hv, ite_eq_left rfl]
  constructor
  · rw [correct]
    change Aeneas.Std.Result.ok (valid (encode v)) = _
    rw [valid, obj, ite_eq_right (by decide), dec]
    rfl
  · simp [GuestAbi.admit, GuestAbi.translate, obj]
    change GuestAbi.check f (encode v) = _
    simp [GuestAbi.check, obj, dec]

/-- For every expression in this bytecode fragment, overflow traps and
successful results are canonical and decode to the source evaluation. -/
theorem compiled (f : GuestAbi.Frame) (e : Expr) (x y p q : U32)
    (xs : List SorobanLean.Wasm.CheckedArithmetic.Value) :
    accepted f x ∧ accepted f y ∧
    match eval x y e with
    | none => execute ⟨encode x, encode y, p, q, xs⟩ (body e) = .trap
    | some v => accepted f v ∧ ∃ p' q',
        execute ⟨encode x, encode y, p, q, xs⟩ (body e) =
          .returned ⟨encode x, encode y, p', q', .i64 (encode v) :: xs⟩ := by
  refine ⟨canonical f x, canonical f y, ?_⟩
  obtain ⟨p',q',h⟩ := body_correct e x y p q xs
  cases he : eval x y e with
  | none => rw [he] at h; exact h
  | some v => rw [he] at h; exact ⟨canonical f v, p', q', h⟩

end Adm.Returns
#assert_module_standard_axioms
#emit_soroban_theorem_type Adm.Returns.canonical
#emit_soroban_theorem_type Adm.Returns.compiled
