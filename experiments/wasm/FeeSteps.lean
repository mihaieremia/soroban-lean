import FeeMemory

namespace FeeExport
open FeeWords WasmPilot Val

structure Activation (σ : Type) where
  world : World σ
  l0 : Val
  l1 : Val
  l2 : Val
  stack : List Val := []

/-- Wrapper and helper instructions. Fuel bounds recursive depth, including calls.
    The sole block has one target immediately followed by unreachable. Its taken
    branch traps. The untaken branch continues. Other branch forms are unsupported. -/
def steps (p : Module) : Nat → Activation σ → Bytes → Option (Activation σ)
  | 0, _, _ => none
  | fuel + 1, s, code =>
    let next := steps p fuel
    match code, s.stack with
    | [], _ => some s -- phase boundary
    | [0x0b], [i64 _] => some s -- helper end
    | [0x0f,0x0b,0,0x0b], [i64 _] => some s -- explicit return before the trap
    | 0x02 :: 0x40 :: rest, [] => next s rest
    | 0x0d :: 0 :: rest, [i32 c] => if c = 0 then next {s with stack := []} rest else none
    | 0x23 :: 128 :: 128 :: 128 :: 128 :: 0 :: rest, xs =>
      next {s with stack := i32 s.world.sp :: xs} rest
    | 0x24 :: 128 :: 128 :: 128 :: 128 :: 0 :: rest, i32 v :: xs =>
      next {s with world.sp := v, stack := xs} rest
    | 0x20 :: i :: rest, xs => do
      let v ← match i with
        | 0 => some s.l0
        | 1 => some s.l1
        | 2 => some s.l2
        | _ => none
      next {s with stack := v :: xs} rest
    | 0x21 :: 0 :: rest, i64 v :: xs => next {s with l0 := i64 v, stack := xs} rest
    | 0x22 :: 2 :: rest, i32 v :: _ => next {s with l2 := i32 v} rest
    | 0x41 :: n :: rest, xs =>
      if n < 64 then next {s with stack := i32 (BitVec.ofNat 32 n) :: xs} rest else none
    | 0x42 :: 255 :: 1 :: rest, xs => next {s with stack := i64 255 :: xs} rest
    | 0x42 :: n :: rest, xs =>
      if n < 64 then next {s with stack := i64 (BitVec.ofNat 64 n) :: xs} rest else none
    | 0xad :: rest, i32 x :: xs => next {s with stack := i64 (x.setWidth 64) :: xs} rest
    | 0x10 :: i :: 128 :: 128 :: 128 :: 0 :: rest, [i32 c, i32 b, i32 a] => do
      let callee ← match i with
        | 130 => some p.helper
        | 131 => some p.guest
        | _ => none
      let t ← next ⟨s.world, i32 a, i32 b, i32 c, []⟩ callee
      let [i64 r] := t.stack | none
      next {s with world := t.world, stack := [i64 r]} rest
    | 0x10 :: 128 :: 128 :: 128 :: 128 :: 0 :: rest, [i64 n, i64 ptr] => do
      let (w, r) ← newVector s.world ptr n
      next {s with world := w, stack := [i64 r]} rest
    | op :: rest, i32 y :: i32 x :: xs => do
      let z ← match op with
        | 0x6a => some (x + y)
        | 0x6b => some (x - y)
        | _ => none
      next {s with stack := i32 z :: xs} rest
    | op :: rest, i64 y :: i64 x :: xs => do
      let z ← match op with
        | 0x83 => some (i64 (x &&& y))
        | 0x84 => some (i64 (x ||| y))
        | 0x86 => some (i64 (x <<< (y.toNat % 64)))
        | 0x52 => some (i32 (if x = y then 0 else 1))
        | _ => none
      next {s with stack := z :: xs} rest
    | _, _ => none

def enter (p : Module) (w : World σ) (x y : Word) : Option (Activation σ) :=
  do
    let frame ← steps p 8 ⟨w, i64 x, i64 y, i32 0, []⟩ (p.entry.take 19)
    let first ← steps p 8 frame ((p.entry.drop 19).take 11)
    steps p 8 first ((p.entry.drop 30).take 11)

/-- The fragment has no loads or calls, so its ordered stores can be applied
    at the boundary. The last write is at the head of the fragment trace. -/
def middle (p : Module) (s : Activation σ) : Option (Activation σ) := do
  let ⟨w, i64 x, i64 y, i32 base, []⟩ := s | none
  let t ← WasmPilot.run {a := x, b := y, base} ((p.entry.drop 41).take 49)
  let ([(i, net), (j, fee)], []) := (t.stores, t.stack) | none
  guard (j+8 ≤ limit ∧ i+8 ≤ limit)
  let mem := store (store w.memory j fee) i net
  pure ⟨{w with memory := mem}, i64 t.a, i64 t.b, i32 t.base, []⟩

def finish (p : Module) (s : Activation σ) : Option (Word × World σ) := do
  let t ← steps p 32 s (p.entry.drop 90)
  let [i64 v] := t.stack | none
  pure (v, t.world)

/-- Only the pinned layout is supported. A successful decode resolves split
    at index 1. Its one local is initialized to zero. -/
def invoke (bytes : Bytes) (w : World σ) (x y : Word) : Option (Word × World σ) := do
  let p ← decode bytes
  guard ((p.entry.drop 123) = [0x0f,0x0b,0,0x0b])
  let start ← enter p w x y
  let after ← middle p start
  finish p after

end FeeExport

#assert_module_standard_axioms
