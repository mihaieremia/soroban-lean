import SorobanLean.Wasm.Composition

namespace CompositionTests
open SorobanLean.Wasm.CheckedArithmetic SorobanLean.Wasm.Composition
open SorobanLean.Wasm.CheckedArithmetic.Value

def sample : Expr := .bin .max
  (.bin .min (.bin .checkedAdd .x .y) (.lit 0xabcdef01))
  (.bin .bitOr (.bin .bitAnd .y (.lit 0xff00ff00)) (.lit 7))

theorem sample_input : eval 9 10 sample = some 19 := rfl
theorem sample_high : eval 0 0xffffffff sample = some 0xff00ff07 := rfl

theorem nested_overflow (x y : U32) (bad : 2^32 ≤ x.toNat + y.toNat) :
    execute ⟨encode x, encode y, 0, 0, []⟩ (body sample) = .trap := by
  rw [trap_iff]
  simp [sample, eval, Op.eval, Nat.not_lt.mpr bad]

theorem right_overflow (suffix : List Value) :
    execute ⟨encode 1, encode 0xffffffff, 7, 8, suffix⟩
      (body (.bin .bitOr .y (.bin .checkedAdd .x .y))) = .trap := by
  rw [trap_iff]
  rfl

theorem packed_maximum (suffix : List Value) :
    ∃ p q, execute ⟨encode 0xfffffffe, encode 1, 7, 8, suffix⟩
      (body (.bin .checkedAdd .x .y)) =
      .returned ⟨encode 0xfffffffe, encode 1, p, q, i64 (encode 0xffffffff) :: suffix⟩ :=
  body_correct (.bin .checkedAdd .x .y) _ _ _ _ _

-- The two scratch locals may have arbitrary initial contents.
theorem preserves_suffix (p q : U32) (xs : List Value) :
    ∃ p' q', execute ⟨encode 9, encode 10, p, q, xs⟩ (body sample) =
      .returned ⟨encode 9, encode 10, p', q', i64 (encode 19) :: xs⟩ :=
  body_correct sample 9 10 p q xs

theorem malformed_branch : execute ⟨0,0,0,0,[i32 1]⟩ [0x04,0x40,0x00] = .invalid := rfl
theorem bad_local_type : execute ⟨0,0,0,0,[i64 4]⟩ [0x21,3] = .invalid := rfl
theorem unknown_instruction : execute ⟨0,0,0,0,[]⟩ [0xff] = .invalid := rfl

end CompositionTests
#assert_module_standard_axioms
