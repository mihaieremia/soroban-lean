import SorobanLean.Wasm.CheckedArithmetic

/-!
A verified compiler for a pure U32 expression fragment. The target consumes
actual instruction bytes. Its only control form is `if {} unreachable end`.
Unsupported instructions or ill-typed stacks are distinct from an overflow
trap. This is a fragment compiler, not a validation of rustc or a Wasm module.
-/
namespace SorobanLean.Wasm.Composition
open CheckedArithmetic CheckedArithmetic.Value

inductive Op where
  | checkedAdd | bitAnd | bitOr | min | max

def Op.eval : Op → U32 → U32 → Option U32
  | .checkedAdd, a, b =>
    if a.toNat + b.toNat < 2^32 then some (.ofNat 32 (a.toNat + b.toNat)) else none
  | .bitAnd, a, b => some (a &&& b)
  | .bitOr, a, b => some (a ||| b)
  | .min, a, b => some (if a < b then a else b)
  | .max, a, b => some (if b < a then a else b)

inductive Expr where
  | x | y
  | lit (v : U32)
  | bin (op : Op) (l r : Expr)

def eval (x y : U32) : Expr → Option U32
  | .x => some x
  | .y => some y
  | .lit v => some v
  | .bin op l r => do
    let a ← eval x y l
    let b ← eval x y r
    op.eval a b

inductive Result where
  | returned (frame : Frame)
  | trap
  | invalid

/-- Single-byte indices and nonnegative one-byte signed LEB128 constants.
Delegate straight-line steps to the existing restricted interpreter. -/
def execute (s : Frame) : Bytes → Result
  | [] => .returned s
  | 0x04 :: 0x40 :: 0x00 :: 0x0b :: bs =>
    match s.stack with
    | i32 c :: xs => if c = 0 then execute {s with stack := xs} bs else .trap
    | _ => .invalid
  | 0x20 :: i :: bs =>
    match run s [0x20,i] with
    | some t => execute t bs
    | none => .invalid
  | 0x21 :: 3 :: bs =>
    match s.stack with
    | i32 q :: xs => execute {s with q, stack := xs} bs
    | _ => .invalid
  | 0x22 :: i :: bs =>
    match run s [0x22,i] with
    | some t => execute t bs
    | none => .invalid
  | 0x42 :: n :: bs =>
    if n < 64 then execute {s with stack := i64 (.ofNat 64 n) :: s.stack} bs else .invalid
  | op :: bs =>
    match run s [op] with
    | some t => execute t bs
    | none => .invalid

/-- Build any 32-bit literal out of eight nibbles. No multibyte immediates. -/
def literal : (n : Nat) → BitVec (4*n) → Bytes
  | 0, _ => [0x42,0]
  | n+1, v => literal n (v.extractLsb' 4 (4*n)) ++
    [0x42,4,0x86,0x42,(v.extractLsb' 0 4).toNat,0x84]

theorem literal_correct (n : Nat) (v : BitVec (4*n)) (s : Frame) (tail : Bytes) :
    execute s (literal n v ++ tail) =
      execute {s with stack := i64 (v.setWidth 64) :: s.stack} tail := by
  induction n generalizing tail with
  | zero =>
    have hz : v = 0 := by
      apply BitVec.eq_of_toNat_eq
      have h := v.isLt
      simp at h ⊢
      omega
    rw [hz]
    rfl
  | succ n ih =>
    let hi := v.extractLsb' 4 (4*n)
    let lo := v.extractLsb' 0 4
    have bound : lo.toNat < 64 := Nat.lt_trans lo.isLt (by decide)
    have eq : hi.setWidth 64 <<< 4 ||| BitVec.ofNat 64 lo.toNat = v.setWidth 64 := by
      have h : BitVec.ofNat 64 lo.toNat = lo.setWidth 64 := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_setWidth_of_le (by decide : 4 ≤ 64)]
      rw [h]
      rw [← BitVec.setWidth_append_eq_shiftLeft_setWidth_or]
      exact congrArg (BitVec.setWidth 64) (BitVec.extractLsb'_append_extractLsb' (x := v)
        (w := 4*n) (len := 4))
    rw [literal, List.append_assoc, ih]
    let t := {s with stack := i64 (hi.setWidth 64 <<< 4) :: s.stack}
    change execute t (0x42 :: lo.toNat :: 0x84 :: tail) = _
    rw [execute, ite_eq_left bound]
    change execute {s with stack := i64 (hi.setWidth 64 <<< 4 ||| BitVec.ofNat 64 lo.toNat) :: s.stack} tail = _
    rw [eq]

def Op.code : Op → Bytes
  | .checkedAdd => [0x22,2,0x6a,0x22,3,0x20,2,0x49,0x04,0x40,0x00,0x0b,0x20,3]
  | .bitAnd => [0x21,3,0xad,0x20,3,0xad,0x83,0xa7]
  | .bitOr => [0x21,3,0xad,0x20,3,0xad,0x84,0xa7]
  | .min => [0x21,3,0x22,2,0xad,0x20,3,0xad,0x20,2,0x20,3,0x49,0x1b,0xa7]
  | .max => [0x21,3,0x22,2,0xad,0x20,3,0xad,0x20,3,0x20,2,0x49,0x1b,0xa7]

def compile : Expr → Bytes
  | .x => [0x20,0,0x42,32,0x88,0xa7]
  | .y => [0x20,1,0x42,32,0x88,0xa7]
  | .lit v => literal 8 v ++ [0xa7]
  | .bin op l r => compile l ++ compile r ++ op.code

def resume (s : Frame) (tail : Bytes) : Option U32 → Result
  | none => .trap
  | some v => execute {s with stack := i32 v :: s.stack} tail

theorem op_correct (op : Op) (a b : U32) (s : Frame) :
    ∃ p q, ∀ tail, execute {s with stack := i32 b :: i32 a :: s.stack} (op.code ++ tail) =
      resume {s with p, q} tail (op.eval a b) := by
  cases op with
  | checkedAdd =>
    refine ⟨b, a+b, fun tail => ?_⟩
    change (if (if a+b < b then 1 else 0 : U32) = 0 then
      execute {s with p := b, q := a+b, stack := i32 (a+b) :: s.stack} tail else .trap) = _
    have carry : a+b < b ↔ 2^32 ≤ a.toNat + b.toNat := by
      rw [BitVec.add_comm, carry_iff, Nat.add_comm b.toNat]
    have sum : a+b = BitVec.ofNat 32 (a.toNat + b.toNat) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add]
    by_cases ok : a.toNat + b.toNat < 2^32
    · simp only [carry]
      simp [Nat.not_le.mpr ok, Op.eval, ok, resume, sum]
    · simp [carry, Nat.le_of_not_gt ok, Op.eval, ok, resume]
  | bitAnd =>
    refine ⟨s.p,b,fun tail => ?_⟩
    change execute {s with q := b, stack := i32 ((a.setWidth 64 &&& b.setWidth 64).setWidth 32) :: s.stack} tail = _
    simp [resume, Op.eval]
  | bitOr =>
    refine ⟨s.p,b,fun tail => ?_⟩
    change execute {s with q := b, stack := i32 ((a.setWidth 64 ||| b.setWidth 64).setWidth 32) :: s.stack} tail = _
    simp [resume, Op.eval]
  | min =>
    refine ⟨a,b,fun tail => ?_⟩
    let m := if (if a < b then 1 else 0 : U32) = 0 then b.setWidth 64 else a.setWidth 64
    change execute {s with p := a, q := b, stack := i32 (m.setWidth 32) :: s.stack} tail = _
    by_cases h : a < b <;> simp [resume, Op.eval, m, h]
  | max =>
    refine ⟨a,b,fun tail => ?_⟩
    let m := if (if b < a then 1 else 0 : U32) = 0 then b.setWidth 64 else a.setWidth 64
    change execute {s with p := a, q := b, stack := i32 (m.setWidth 32) :: s.stack} tail = _
    by_cases h : b < a <;> simp [resume, Op.eval, m, h]

/-- For any continuation the compiled code either produces the source
result or traps before executing the continuation. Scratch locals 2 and 3
are private to the expression. Inputs and the stack suffix are preserved. -/
theorem compile_correct (e : Expr) (x y p q : U32) (xs : List Value) :
    ∃ p' q', ∀ tail,
      execute ⟨encode x, encode y, p, q, xs⟩ (compile e ++ tail) =
      resume ⟨encode x, encode y, p', q', xs⟩ tail (eval x y e) := by
  induction e generalizing p q xs with
  | x =>
    refine ⟨p,q,fun tail => ?_⟩
    change execute ⟨encode x, encode y, p, q, i32 ((encode x >>> 32).setWidth 32) :: xs⟩ tail = _
    simp [unpack, resume, eval]
  | y =>
    refine ⟨p,q,fun tail => ?_⟩
    change execute ⟨encode x, encode y, p, q, i32 ((encode y >>> 32).setWidth 32) :: xs⟩ tail = _
    simp [unpack, resume, eval]
  | lit v =>
    refine ⟨p,q,fun tail => ?_⟩
    rw [compile, List.append_assoc, literal_correct]
    change execute ⟨encode x, encode y, p, q, i32 ((v.setWidth 64).setWidth 32) :: xs⟩ tail = _
    simp [resume, eval]
  | bin op l r ihl ihr =>
    obtain ⟨pa,qa,ha⟩ := ihl p q xs
    cases ea : eval x y l with
    | none =>
      refine ⟨pa,qa,fun tail => ?_⟩
      simp only [compile, List.append_assoc, ha, eval, ea, Bind.bind, Option.bind, resume]
    | some a =>
      obtain ⟨pb,qb,hb⟩ := ihr pa qa (i32 a :: xs)
      cases eb : eval x y r with
      | none =>
        refine ⟨pb,qb,fun tail => ?_⟩
        simp only [compile, List.append_assoc, ha, hb, eval, ea, eb, Bind.bind, Option.bind, resume]
      | some b =>
        obtain ⟨pc,qc,hc⟩ := op_correct op a b ⟨encode x, encode y, pb, qb, xs⟩
        refine ⟨pc,qc,fun tail => ?_⟩
        simp only [compile, List.append_assoc, ha, hb, eval, ea, eb, Bind.bind, Option.bind, resume]
        exact hc tail

/-- Pack the successful result back into Soroban's canonical U32 encoding. -/
def body (e : Expr) : Bytes := compile e ++ [0xad] ++ pack

theorem body_correct (e : Expr) (x y p q : U32) (xs : List Value) :
    ∃ p' q', execute ⟨encode x, encode y, p, q, xs⟩ (body e) =
      match eval x y e with
      | none => Result.trap
      | some v => Result.returned ⟨encode x, encode y, p', q', i64 (encode v) :: xs⟩ := by
  obtain ⟨p',q',h⟩ := compile_correct e x y p q xs
  refine ⟨p',q',?_⟩
  rw [body, List.append_assoc, h]
  cases eval x y e <;> rfl

theorem trap_iff (e : Expr) (x y p q : U32) (xs : List Value) :
    execute ⟨encode x, encode y, p, q, xs⟩ (body e) = .trap ↔ eval x y e = none := by
  obtain ⟨_,_,h⟩ := body_correct e x y p q xs
  rw [h]
  cases eval x y e <;> simp

end SorobanLean.Wasm.Composition
#assert_module_standard_axioms
