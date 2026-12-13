import SorobanLean.ProofAudit

/-! A straight-line interpreter and checked-addition rule for two synthetic
Soroban exports. Block boundaries and branch targets are checked by the
caller. Unsupported opcodes, immediates or stack shapes yield none. -/
namespace SorobanLean.Wasm.CheckedArithmetic

abbrev Word := BitVec 64
abbrev U32 := BitVec 32
abbrev Bytes := List Nat

inductive Value where
  | i32 (x : U32)
  | i64 (x : Word)

open Value

structure Frame where
  x : Word
  y : Word
  p : U32 := 0
  q : U32 := 0
  stack : List Value := []

def encode (x : U32) : Word := (x.setWidth 64 <<< 32) ||| 4

/-- Only one-byte local indices and two forms of signed LEB128 constants
    occur. The top of the stack is the head. -/
def run (s : Frame) : Bytes → Option Frame
  | [] => some s
  | 0x20 :: i :: bs => do
    let x ← match i with
      | 0 => some (i64 s.x)
      | 1 => some (i64 s.y)
      | 2 => some (i32 s.p)
      | 3 => some (i32 s.q)
      | _ => none
    run {s with stack := x :: s.stack} bs
  | 0x22 :: i :: bs =>
    match i, s.stack with
    | 0, i64 x :: _ => run {s with x} bs
    | 1, i64 y :: _ => run {s with y} bs
    | 2, i32 p :: _ => run {s with p} bs
    | 3, i32 q :: _ => run {s with q} bs
    | _, _ => none
  | 0x42 :: 255 :: 1 :: bs => run {s with stack := i64 255 :: s.stack} bs
  | 0x42 :: n :: bs =>
    if n < 64 then run {s with stack := i64 (.ofNat 64 n) :: s.stack} bs else none
  | op :: bs =>
    match op, s.stack with
    | 0x1b, i32 c :: i64 y :: i64 x :: xs =>
      run {s with stack := i64 (if c = 0 then y else x) :: xs} bs
    | 0x49, i32 y :: i32 x :: xs =>
      run {s with stack := i32 (if x < y then 1 else 0) :: xs} bs
    | 0x52, i64 y :: i64 x :: xs =>
      run {s with stack := i32 (if x = y then 0 else 1) :: xs} bs
    | 0x54, i64 y :: i64 x :: xs =>
      run {s with stack := i32 (if x < y then 1 else 0) :: xs} bs
    | 0x6a, i32 y :: i32 x :: xs => run {s with stack := i32 (x + y) :: xs} bs
    | 0x83, i64 y :: i64 x :: xs => run {s with stack := i64 (x &&& y) :: xs} bs
    | 0x84, i64 y :: i64 x :: xs => run {s with stack := i64 (x ||| y) :: xs} bs
    | 0x86, i64 y :: i64 x :: xs =>
      run {s with stack := i64 (x <<< (y.toNat % 64)) :: xs} bs
    | 0x88, i64 y :: i64 x :: xs =>
      run {s with stack := i64 (x >>> (y.toNat % 64)) :: xs} bs
    | 0xa7, i64 x :: xs => run {s with stack := i32 (x.setWidth 32) :: xs} bs
    | 0xad, i32 x :: xs => run {s with stack := i64 (x.setWidth 64) :: xs} bs
    | _, _ => none

/-- Test the low byte, as in the actual wrappers. The caller interprets
    a nonzero i32 as the condition for br_if. -/
def tagTest (i : Nat) : Bytes := [0x20,i,0x42,255,1,0x83,0x42,4,0x52]

def chooseMin : Bytes :=
  [0x20,0,0x42,32,0x88,0x22,0,0x20,1,0x42,32,0x88,0x22,1,0x20,0,0x20,1,0x54,0x1b]

def checkSum : Bytes := [0xa7,0x22,2,0x20,0,0xa7,0x6a,0x22,3,0x20,2,0x49]

def pack : Bytes := [0x42,32,0x86,0x42,4,0x84]
def packSum : Bytes := [0x20,3,0xad] ++ pack

theorem tag_ok (a : U32) : encode a &&& 255 = 4 := by
  have zero : (a.setWidth 64 <<< 32) &&& 255 = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [show (255 : Word) = (BitVec.allOnes 8).setWidth 64 by rfl]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
    by_cases h : i < 32
    · simp [h]
    · simp [show ¬ i < 8 by omega]
  rw [encode, BitVec.and_or_distrib_right, zero, BitVec.zero_or]
  rfl

theorem unpack (a : U32) : encode a >>> 32 = a.setWidth 64 := by
  rw [encode, BitVec.ushiftRight_or_distrib, show (4 : Word) >>> 32 = 0#64 by rfl, BitVec.or_zero]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth_of_le (by decide),
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have bound := a.isLt
  omega

theorem min_correct (a b : U32) :
    run ⟨encode a, encode b, 0, 0, []⟩ chooseMin =
      some ⟨a.setWidth 64, b.setWidth 64, 0, 0, [i64 ((min a b).setWidth 64)]⟩ := by
  let x := encode a >>> 32
  let y := encode b >>> 32
  change some (Frame.mk x y 0 0 [i64 (if (if x < y then 1 else 0 : U32) = 0 then y else x)]) = _
  have lt : a.setWidth 64 < b.setWidth 64 ↔ a < b := BitVec.setWidth_lt_setWidth_iff_of_le (by decide)
  by_cases h : a < b <;> simp [x, y, unpack, lt, h, BitVec.min_def] <;> split <;>
    apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), BitVec.lt_def, BitVec.le_def] at * <;>
    omega

theorem carry_iff (a b : U32) : (a + b < a) ↔ 2^32 ≤ a.toNat + b.toNat := by
  rw [BitVec.lt_def, BitVec.toNat_add]
  have ha := a.isLt
  have hb := b.isLt
  omega

/-- No relationship between the two summands is assumed. The branch flag
    reports precisely the failure of representability, while q holds the
    wrapped result. -/
theorem sum_correct (a b : U32) (other : Word) :
    run ⟨b.setWidth 64, other, 0, 0, [i64 (a.setWidth 64)]⟩ checkSum =
      some ⟨b.setWidth 64, other, a, a + b,
        [i32 (if 2^32 ≤ a.toNat + b.toNat then 1 else 0)]⟩ := by
  let x := (a.setWidth 64).setWidth 32
  let y := (b.setWidth 64).setWidth 32
  change some (Frame.mk (b.setWidth 64) other x (x + y) [i32 (if x + y < x then 1 else 0)]) = _
  have trim (v : U32) : (v.setWidth 64).setWidth 32 = v := by simp
  simp only [x, y, trim, carry_iff]

end SorobanLean.Wasm.CheckedArithmetic

#assert_module_standard_axioms
