import FeeWords

namespace WasmPilot
open FeeWords

inductive Val where
  | i32 : BitVec 32 → Val
  | i64 : Word → Val

structure Machine where
  a : Word
  b : Word
  base : BitVec 32
  stack : List Val := []
  stores : List (Nat × Word) := []

open Val

/-- Each case consumes one instruction. Only immediate encodings used here are supported. -/
def run (s : Machine) : List Nat → Option Machine
  | [] => some s
  | 0x20 :: i :: rest => do
    let x ← match i with
      | 0 => some (i64 s.a)
      | 1 => some (i64 s.b)
      | 2 => some (i32 s.base)
      | _ => none
    run {s with stack := x :: s.stack} rest
  | 0x22 :: i :: rest =>
    match s.stack, i with
    | i64 v :: _, 0 => run {s with a := v} rest
    | i64 v :: _, 1 => run {s with b := v} rest
    | _, _ => none
  | 0x42 :: n :: rest =>
    if n < 64 then run {s with stack := i64 (BitVec.ofNat 64 n) :: s.stack} rest else none
  | 0x1b :: rest =>
    match s.stack with
    | i32 c :: i64 y :: i64 x :: xs =>
      run {s with stack := i64 (if c = 0 then y else x) :: xs} rest
    | _ => none
  | 0x37 :: 3 :: off :: rest =>
    match s.stack with
    | i64 x :: i32 p :: xs =>
      if off < 128 then run {s with stack := xs, stores := (p.toNat + off, x) :: s.stores} rest else none
    | _ => none
  | op :: rest =>
    match s.stack with
    | i64 y :: i64 x :: xs => do
      let z ← match op with
        | 0x88 => some (i64 (x >>> (y.toNat % 64)))
        | 0x86 => some (i64 (x <<< (y.toNat % 64)))
        | 0x54 => some (i32 (if x < y then 1 else 0))
        | 0x84 => some (i64 (x ||| y))
        | 0x7d => some (i64 (x - y))
        | _ => none
      run {s with stack := z :: xs} rest
    | _ => none

def observed (a b : Word) (base : BitVec 32) : Option (Word × Word) := do
  let s ← run {a, b, base} body
  match s.stores, s.stack with
  | [(_, x), (_, y)], [] => some (x, y)
  | _, _ => none

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem agrees (a b : Word) (base : BitVec 32) :
    observed a b base = exec a b none [] body := by
  rw [decoded]
  change some (tag ((a >>> 32) - (if (if (b >>> 32) < (a >>> 32) then 1 else 0 : BitVec 32) = 0
    then a >>> 32 else b >>> 32)), tag (if (if (b >>> 32) < (a >>> 32) then 1 else 0 : BitVec 32) = 0
    then a >>> 32 else b >>> 32)) = _
  by_cases h : (b >>> 32) < (a >>> 32) <;> simp [h]

end WasmPilot

#assert_module_standard_axioms
