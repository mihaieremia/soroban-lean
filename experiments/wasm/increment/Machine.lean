import Sections

namespace IncrementExport

open FeeExport

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Lean Elab Term in
elab "incrementBytes" : term => do
  let some file ← IO.getEnv "SRBL_INCREMENT_WASM" | throwError "supply the checked Increment module"
  let bytes ← IO.FS.readBinFile file
  return toExpr (bytes.data.toList.map UInt8.toNat)

def pinned : Bytes := incrementBytes

structure Program where
  has : Bytes
  checkTag : Bytes
  checkMax : Bytes
  finish : Bytes

/-- Only the pinned module layout is supported. Import order is the function
    index order. Function 4 consumes no arguments, returns i64, and has one
    i64 local. The memory and immutable global have no instruction users. -/
def decode (bytes : Bytes) : Option Program := do
  guard (bytes.take 8 = [0,97,115,109,1,0,0,0])
  let rest ← expect 1 [3,0x60,2,0x7e,0x7e,1,0x7e,0x60,3,0x7e,0x7e,0x7e,1,0x7e,
                         0x60,0,1,0x7e] (bytes.drop 8)
  let host := fun name ty => [1] ++ ascii "l" ++ [1] ++ ascii name ++ [0,ty]
  let rest ← expect 2 ([4] ++ host "0" 0 ++ host "1" 0 ++ host "_" 1 ++ host "8" 0) rest
  let rest ← expect 3 [1,2] rest
  let rest ← expect 5 [1,0,16] rest
  let rest ← expect 6 [1,0x7f,0,0x41,0x80,0x80,0xc0,0,0x0b] rest
  let rest ← expect 7 ([3,6] ++ ascii "memory" ++ [2,0,9] ++ ascii "increment" ++ [0,4,1,95,3,0]) rest
  let (code, rest) ← sectionOf 10 rest
  let 1 :: functions := code | none
  let (body, []) ← sized functions | none
  let 1 :: 1 :: 0x7e :: entry := body | none
  let rest ← expect 0 ([17] ++ ascii "contractenvmetav0" ++ [0,0,0,0,0,0,0,30,0,0,0,0]) rest
  guard (metadata 16 rest)
  -- Shape of two nested void blocks around one void if, without else.
  -- br_if depths 1 and 2 exit the inner and outer blocks respectively.
  -- Each label targets unreachable. Normal completion is an explicit return.
  guard (entry.take 4 = [2,64,2,64])
  guard ((entry.drop 19).take 2 = [4,64])
  guard ((entry.drop 42).take 2 = [0x0d,1])
  guard ((entry.drop 58).take 3 = [0x0d,2,0x0b])
  guard (entry.drop 107 = [0x0f,0x0b,0,0x0b,0,0x0b])
  pure ⟨(entry.drop 4).take 15, (entry.drop 21).take 21,
        (entry.drop 44).take 14, (entry.drop 61).take 46⟩

-- Materialize slices as literals to keep evaluation depth small. The decoded
-- equality below checks these boundaries against the full module in Lean.
open Lean Elab Term in
elab "byteRange" start:num stop:num : term => do
  let some file ← IO.getEnv "SRBL_INCREMENT_WASM" | throwError "missing module"
  let bytes ← IO.FS.readBinFile file
  return toExpr ((bytes.extract start.getNat stop.getNat).data.toList.map UInt8.toNat)

def program : Program :=
  ⟨byteRange 0x72 0x81, byteRange 0x83 0x98, byteRange 0x9a 0xa8, byteRange 0xab 0xd9⟩

theorem decoded : decode pinned = some program := by rfl
theorem reject_import : decode (pinned.set 0x22 49) = none := by rfl
theorem reject_export : decode (pinned.set 0x62 0) = none := by rfl
theorem reject_branch : decode (pinned.set 0x99 0) = none := by rfl

abbrev Word := BitVec 64

/-- Nonnegative signed LEB128 immediates, up to 7 bytes for this module. -/
def immediate : Nat → Bytes → Option (Nat × Bytes)
  | fuel + 1, b :: bs => do
    if b < 64 then return (b, bs)
    guard (128 ≤ b ∧ b < 256)
    let (n, rest) ← immediate fuel bs
    pure (b - 128 + 128 * n, rest)
  | _, _ => none

def encode (x : BitVec 32) : Word := BitVec.ofNat 64 (x.toNat * 2^32 + 4)

/-- Uppercase letters of this one small symbol use 6-bit codes 12 through 37. -/
def key : Word := BitVec.ofNat 64
  ("COUNTER".toList.foldl (fun n c => 64*n + (c.toNat - 'A'.toNat + 12)) 0 * 256 + 14)

structure Ledger (σ : Type) where
  counter : Option Word
  instanceTTL : Nat
  codeTTL : Nat
  other : σ

def extend (ttl : Nat) : Nat := if ttl ≤ 50 then 100 else ttl

inductive Host where
  | has | get | put | ttl
  deriving DecidableEq

inductive Fault where
  | unsupported | trap | denied (call : Host)

inductive Value where
  | i64 (n : Word)
  | flag (b : Bool)  -- the only i32 producers are comparisons

open Value

structure Frame (σ : Type) where
  ledger : Ledger σ
  local0 : Word := 0
  stack : List Value := []

abbrev Run (α : Type) := Except Fault α

/-- Each recursive call consumes one instruction. Only supported signatures
    and stack shapes proceed. Host mutations remain tentative until return. -/
def steps (deny : Option Host) : Nat → Frame σ → Bytes → Run (Frame σ)
  | 0, _, _ => .error .unsupported
  | fuel + 1, s, code =>
    let next := steps deny fuel
    match code, s.stack with
    | [], _ => .ok s
    | 0x42 :: rest, xs =>
      match immediate 7 rest with
      | none => .error .unsupported
      | some (n, tail) => next {s with stack := i64 (BitVec.ofNat 64 n) :: xs} tail
    | 0x20 :: 0 :: rest, xs => next {s with stack := i64 s.local0 :: xs} rest
    | 0x22 :: 0 :: rest, i64 x :: _ => next {s with local0 := x} rest
    | 0x1a :: rest, _ :: xs => next {s with stack := xs} rest
    | 0x10 :: 0 :: rest, [i64 2, i64 k] =>
      if k ≠ key then .error .unsupported else
      if deny = some .has then .error (.denied .has) else
      next {s with stack := [i64 (if s.ledger.counter.isSome then 1 else 0)]} rest
    | 0x10 :: 1 :: rest, [i64 2, i64 k] =>
      if k ≠ key then .error .unsupported else
      if deny = some .get then .error (.denied .get) else
      match s.ledger.counter with
      | none => .error (.denied .get)
      | some x => next {s with stack := [i64 x]} rest
    | 0x10 :: 2 :: rest, [i64 2, i64 v, i64 k] =>
      if k ≠ key then .error .unsupported else
      if deny = some .put then .error (.denied .put) else
      next {s with ledger.counter := some v, stack := [i64 2]} rest
    | 0x10 :: 3 :: rest, [i64 hi, i64 lo] =>
      if lo ≠ encode 50 ∨ hi ≠ encode 100 then .error .unsupported else
      if deny = some .ttl then .error (.denied .ttl) else
      next {s with ledger.instanceTTL := extend s.ledger.instanceTTL,
                   ledger.codeTTL := extend s.ledger.codeTTL, stack := [i64 2]} rest
    | op :: rest, i64 y :: i64 x :: xs =>
      let push := fun z => next {s with stack := z :: xs} rest
      match op with
      | 0x51 => push (flag (x == y))
      | 0x52 => push (flag (x != y))
      | 0x83 => push (i64 (x &&& y))
      | 0x88 => push (i64 (x >>> (y.toNat % 64)))
      | 0x86 => push (i64 (x <<< (y.toNat % 64)))
      | 0x7c => push (i64 (x + y))
      | _ => .error .unsupported
    | _, _ => .error .unsupported

def test (deny : Option Host) (s : Frame σ) (code : Bytes) : Run (Bool × Frame σ) := do
  let t ← steps deny 16 s code
  let [flag b] := t.stack | throw .unsupported
  pure (b, {t with stack := []})

def prepare (deny : Option Host) (p : Program) (ledger : Ledger σ) : Run (Frame σ) := do
  let (present, s) ← test deny {ledger} p.has
  if !present then return s
  let (wrong, t) ← test deny s p.checkTag
  if wrong then throw .trap
  let (overflow, u) ← test deny t p.checkMax
  if overflow then throw .trap
  return u

def execute (deny : Option Host) (p : Program) (ledger : Ledger σ) : Run (Word × Ledger σ) := do
  let s ← prepare deny p ledger
  let t ← steps deny 16 s p.finish
  let [i64 result] := t.stack | throw .unsupported
  return (result, t.ledger)

/-- Unsupported code earns no outcome. A trap or failed import discards
    all tentative state, including a write preceding a denied extension. -/
def invoke (bytes : Bytes) (deny : Option Host) (ledger : Ledger σ) :
    Option (Run Word × Ledger σ) := do
  let p ← decode bytes
  match execute deny p ledger with
  | .error .unsupported => none
  | .error e => some (.error e, ledger)
  | .ok (result, next) => some (.ok result, next)

end IncrementExport

#assert_module_standard_axioms
