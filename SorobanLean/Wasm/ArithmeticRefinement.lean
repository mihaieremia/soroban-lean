import SorobanLean.Wasm.CheckedArithmetic

/-!
Reusable rules for the restricted straight-line interpreter. The caller
decodes canonical U32 input words, runs the checked sum fragment, and
consumes the comparison flag before repacking the result.
-/
namespace SorobanLean.Wasm.ArithmeticRefinement

open CheckedArithmetic CheckedArithmetic.Value

/-- Unpack local zero into itself, leave local one unchanged, unpack its
payload on the operand stack and check their sum. -/
def addPrefix : Bytes :=
  [0x20,0,0x42,32,0x88,0x22,0,0x20,1,0x42,32,0x88] ++ checkSum

/-- `local.tee 0` leaves a copy below the result flag. -/
theorem add_continue (x y p q : U32) (xs : List Value) (tail : Bytes) :
    run ⟨encode x, encode y, p, q, xs⟩ (addPrefix ++ tail) =
      run ⟨x.setWidth 64, encode y, y, y + x,
        i32 (if 2^32 ≤ x.toNat + y.toNat then 1 else 0) :: i64 (x.setWidth 64) :: xs⟩ tail := by
  let a := encode x >>> 32
  let b := encode y >>> 32
  let u := b.setWidth 32
  let v := a.setWidth 32
  simp only [addPrefix, checkSum, List.cons_append, List.nil_append, run, Bind.bind, Option.bind, show (32 : Nat) < 64 by decide, ite_true]
  change run ⟨a, encode y, u, u + v,
    i32 (if u + v < u then 1 else 0) :: i64 a :: xs⟩ tail = _
  have trim (z : U32) : (z.setWidth 64).setWidth 32 = z := by simp
  simp only [u, v, a, b, unpack, trim, carry_iff, Nat.add_comm y.toNat x.toNat]

def decode (w : Word) : Option U32 :=
  let v := (w >>> 32).setWidth 32
  if encode v = w then some v else none

theorem decode_iff (w : Word) (v : U32) : decode w = some v ↔ w = encode v := by
  unfold decode
  dsimp only
  constructor
  · split
    · intro h
      rw [← Option.some.inj h]
      exact Eq.symm (by assumption)
    · simp
  · rintro rfl
    simp [unpack]

/-- Branch on the wrapping comparison flag, preserving an arbitrary stack
suffix. Unknown frame shapes are rejected. This wrapper models the calling
convention explicitly and does not decode a Wasm module. -/
def finish (xs : List Value) (f : Frame) : Option (List Value) :=
  match f.stack with
  | [i32 flag] => if flag = 0 then some (i64 (encode f.q) :: xs) else none
  | _ => none

def checkedAdd (a b : Word) (xs : List Value) : Option (List Value) := do
  let x ← decode a
  let y ← decode b
  let f ← run ⟨y.setWidth 64, b, 0, 0, [i64 (x.setWidth 64)]⟩ checkSum
  finish xs f

theorem checked_add (x y : U32) (xs : List Value) :
    checkedAdd (encode x) (encode y) xs =
      if x.toNat + y.toNat < 2^32 then
        some (i64 (encode (.ofNat 32 (x.toNat + y.toNat))) :: xs)
      else none := by
  have sum : x + y = BitVec.ofNat 32 (x.toNat + y.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
  unfold checkedAdd
  rw [(decode_iff _ x).mpr rfl, (decode_iff _ y).mpr rfl]
  simp only [Bind.bind, Option.bind, sum_correct, finish]
  by_cases h : x.toNat + y.toNat < 2^32
  · simp [h, Nat.not_le.mpr h, sum]
  · simp [h, Nat.le_of_not_gt h]

theorem success_iff (a b : Word) (xs ys : List Value) :
    checkedAdd a b xs = some ys ↔
      ∃ x y, a = encode x ∧ b = encode y ∧ x.toNat + y.toNat < 2^32 ∧
        ys = i64 (encode (.ofNat 32 (x.toNat + y.toNat))) :: xs := by
  constructor
  · intro h
    cases ha : decode a with
    | none => simp [checkedAdd, ha] at h
    | some x =>
      cases hb : decode b with
      | none => simp [checkedAdd, ha, hb] at h
      | some y =>
        have ax := (decode_iff a x).mp ha
        have by' := (decode_iff b y).mp hb
        rw [ax, by', checked_add] at h
        split at h
        · exact ⟨x, y, ax, by', by assumption, (Option.some.inj h).symm⟩
        · contradiction
  · rintro ⟨x,y,rfl,rfl,ok,rfl⟩
    rw [checked_add, ite_eq_left ok]

end SorobanLean.Wasm.ArithmeticRefinement
#assert_module_standard_axioms
