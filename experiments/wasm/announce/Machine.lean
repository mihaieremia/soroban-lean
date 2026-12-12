import Sections

namespace Announce
open FeeExport

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Lean Elab Term in
elab "announceBytes" : term => do
  let some file ← IO.getEnv "SRBL_ANNOUNCE_WASM" | throwError "supply the checked module"
  let bytes ← IO.FS.readBinFile file
  return toExpr (bytes.data.toList.map UInt8.toNat)

def pinned : Bytes := announceBytes

/-- Only function 6 is entered. No start, table, element or data section.
    The two other exported bodies are unreachable from the supported instructions. -/
def decode (bytes : Bytes) : Option Bytes := do
  guard (bytes.take 8 = [0,97,115,109,1,0,0,0])
  let rest ← expect 1 [4,0x60,2,0x7e,0x7e,1,0x7e,0x60,1,0x7e,1,0x7e,
                      0x60,3,0x7e,0x7e,0x7e,1,0x7e,0x60,0,1,0x7e] (bytes.drop 8)
  let host := fun m n ty => [1] ++ ascii m ++ [1] ++ ascii n ++ [0,ty]
  let rest ← expect 2 ([6] ++ host "v" "g" 0 ++ host "a" "0" 1 ++ host "x" "1" 0 ++
                        host "l" "1" 0 ++ host "l" "0" 0 ++ host "l" "_" 2) rest
  let rest ← expect 3 [3,0,3,1] rest
  let rest ← expect 5 [1,0,16] rest
  let top := [0x41,0x80,0x80,0xc0,0,0x0b]
  let rest ← expect 6 ([2,0x7f,1] ++ top ++ [0x7f,0] ++ top) rest
  let rest ← expect 7 ([5,6] ++ ascii "memory" ++ [2,0,14] ++ ascii "announce_limit" ++
                        [0,6,9] ++ ascii "get_limit" ++ [0,7,9] ++ ascii "set_limit" ++ [0,8,1,95,3,1]) rest
  let (code, rest) ← sectionOf 10 rest
  let 3 :: funcs := code | none
  let (1 :: 1 :: 0x7f :: entry, more) ← sized funcs | none
  let (_, last) ← sized more
  let (_, []) ← sized last | none
  let rest ← expect 0 ([17] ++ ascii "contractenvmetav0" ++ [0,0,0,0,0,0,0,28,0,0,0,0]) rest
  guard (metadata 16 rest)
  guard ((entry.drop 30).take 2 = [4,64] ∧ entry.drop 103 = [0x0f,0x0b,0,0x0b])
  return entry

def topic : Word := BitVec.ofNat 64
  ("LIMIT".toList.foldl (fun n c => 64*n + (c.toNat - 'A'.toNat + 12)) 0 * 256 + 14)

def encode (x : BitVec 32) : Word := (x.zeroExtend 64 <<< 32) ||| 4
def author : Word := 77                 -- relative slot 0
def topics : Word := (2 <<< 32) ||| 75  -- relative slot 1

structure Resources where
  authorized : Bool
  vectorSlot : Bool
  eventSlot : Bool

structure Ledger (σ : Type) where
  events : List (Word × Word)
  storage : σ

inductive Fault where
  | trap | unauthorized | vectorFull | eventFull

inductive Val where
  | i32 (x : BitVec 32)
  | i64 (x : Word)

open Val

structure Frame where
  sp : BitVec 32 := 1048576
  base : BitVec 32 := 0
  mem : Memory := fun _ => 0
  stack : List Val := []
  checked : Option Word := none
  vector : Option Word := none
  event : Option (Word × Word) := none

abbrev Result := Option (Except Fault (Option Word × Frame))

/-- Each case consumes one instruction. Only immediates encountered in this
    function are admitted. A missing transition never yields a modeled fault. -/
def run (r : Resources) (address value : Word) : Nat → Frame → Bytes → Result
  | 0, _, _ => none
  | fuel + 1, s, code =>
    let next := run r address value fuel
    let stack := fun xs => next {s with stack := xs}
    let push := fun v => stack (v :: s.stack)
    match code, s.stack with
    | [], _ => some (.ok (none, s))
    | 0x23 :: 0 :: bs, _ => push (i32 s.sp) bs
    | 0x24 :: 0 :: bs, i32 p :: xs => next {s with sp := p, stack := xs} bs
    | 0x20 :: 0 :: bs, _ => push (i64 address) bs
    | 0x20 :: 1 :: bs, _ => push (i64 value) bs
    | 0x20 :: 2 :: bs, _ => push (i32 s.base) bs
    | 0x22 :: 2 :: bs, i32 p :: _ => next {s with base := p} bs
    | 0x41 :: n :: bs, _ => if n < 64 then push (i32 (.ofNat 32 n)) bs else none
    | 0x42 :: 255 :: 1 :: bs, _ => push (i64 255) bs
    | 0x42 :: 205 :: 0 :: bs, _ => push (i64 77) bs
    | 0x42 :: 142 :: 190 :: 148 :: 140 :: 245 :: 2 :: bs, _ => push (i64 100151926542) bs
    | 0x42 :: 132 :: 128 :: 128 :: 128 :: 16 :: bs, _ => push (i64 4294967300) bs
    | 0x42 :: 132 :: 128 :: 128 :: 128 :: 112 :: bs, _ => push (i64 (-4294967292)) bs
    | 0x42 :: n :: bs, _ => if n < 64 then push (i64 (.ofNat 64 n)) bs else none
    | 0x6a :: bs, i32 y :: i32 x :: xs => stack (i32 (x+y) :: xs) bs
    | 0x6b :: bs, i32 y :: i32 x :: xs => stack (i32 (x-y) :: xs) bs
    | 0x72 :: bs, i32 y :: i32 x :: xs => stack (i32 (x ||| y) :: xs) bs
    | 0x45 :: bs, i32 x :: xs => stack (i32 (if x = 0 then 1 else 0) :: xs) bs
    | 0x52 :: bs, i64 y :: i64 x :: xs => stack (i32 (if x != y then 1 else 0) :: xs) bs
    | 0x83 :: bs, i64 y :: i64 x :: xs => stack (i64 (x &&& y) :: xs) bs
    | 0x84 :: bs, i64 y :: i64 x :: xs => stack (i64 (x ||| y) :: xs) bs
    | 0x86 :: bs, i64 y :: i64 x :: xs => stack (i64 (x <<< (y.toNat % 64)) :: xs) bs
    | 0xad :: bs, i32 x :: xs => stack (i64 (x.zeroExtend 64) :: xs) bs
    | 0x04 :: 64 :: bs, [i32 b] =>
      if b = 0 then some (.error .trap) else stack [] bs
    | 0x37 :: 3 :: off :: bs, i64 x :: i32 p :: xs =>
      let a := p.toNat + off
      if off < 128 ∧ a+8 ≤ limit then next {s with mem := store s.mem a x, stack := xs} bs else none
    | 0x29 :: 3 :: 0 :: bs, i32 p :: xs =>
      if p.toNat+8 ≤ limit then stack (i64 (load s.mem p.toNat) :: xs) bs else none
    | 0x1a :: bs, _ :: xs => stack xs bs
    | 0x10 :: 1 :: bs, [i64 a] =>
      if a ≠ author then none else
      if !r.authorized then some (.error .unauthorized) else
      next {s with checked := some a, stack := [i64 2]} bs
    | 0x10 :: 0 :: bs, [i64 n, i64 p] =>
      let first := (p >>> 32).toNat
      if n ≠ encode 1 ∨ p ≠ encode (.ofNat 32 first) ∨ first+8 > limit ∨ s.vector.isSome then none else
      if !r.vectorSlot then some (.error .vectorFull) else
      next {s with vector := some (load s.mem first), stack := [i64 topics]} bs
    | 0x10 :: 2 :: bs, [i64 data, i64 ref] => do
      let key ← s.vector
      if ref ≠ topics ∨ s.event.isSome then none else
      if !r.eventSlot then some (.error .eventFull) else
      next {s with event := some (key, data), stack := [i64 2]} bs
    | [0x0f,0x0b,0,0x0b], [i64 ret] => some (.ok (some ret, {s with stack := []}))
    | _, _ => none

/-- At offset 28 the two tag comparisons are on the stack, before i32.or. -/
def start (bytes : Bytes) (r : Resources) (address value : Word) : Result := do
  let code ← decode bytes
  run r address value 16 {} (code.take 28)

/-- Only a normal return can append an event. The observation includes
    authorization, SP and result, excluding transient memory and diagnostics. -/
def invoke (bytes : Bytes) (r : Resources) (address value : Word) (ledger : Ledger σ) :
    Option (Except Fault (Word × Option Word × BitVec 32) × Ledger σ) := do
  let .ok (none, frame) ← start bytes r address value | none
  let code ← decode bytes
  match ← run r address value 48 frame (code.drop 28) with
  | .error e => return (.error e, ledger)
  | .ok (none, _) => none
  | .ok (some result, s) =>
    return (.ok (result, s.checked, s.sp), {ledger with events := ledger.events ++ s.event.toList})

end Announce
#assert_module_standard_axioms
