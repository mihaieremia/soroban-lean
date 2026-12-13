import SorobanLean.Wasm.CheckedArithmetic

namespace Translation
open SorobanLean.Wasm.CheckedArithmetic Value

/-- All bytes come from a wasm-tools validated module. Read unsigned section
sizes up to 16383. Count and index vectors below use single byte indices. -/
def sized (input : Bytes) : Option (Bytes × Bytes) := do
  let a :: bs := input | none
  let (n, tail) ← if a < 128 then some (a, bs) else do
    let b :: rest := bs | none
    guard (b < 128)
    pure (a - 128 + 128 * b, rest)
  let part := tail.take n
  guard (part.length = n)
  pure (part, tail.drop n)

def sectionOf (id : Nat) (input : Bytes) : Option (Bytes × Bytes) := do
  let i :: rest := input | none
  guard (i = id)
  sized rest

def entry (name : Bytes) : Nat → Bytes → Option Nat
  | 0, _ => none
  | n+1, bs => do
    let (key, kind :: idx :: rest) ← sized bs | none
    guard (idx < 128)
    if key = name then
      guard (kind = 0)
      pure idx
    else entry name n rest

def nthBody : Nat → Bytes → Option Bytes
  | 0, bs => Prod.fst <$> sized bs
  | i+1, bs => do
    let (_, rest) ← sized bs
    nthBody i rest

def prefixCode : Bytes :=
  [0,2,64] ++ tagTest 0 ++ [0x0d,0] ++ tagTest 1 ++ [0x0d,0]

/-- Import-free modules with only (i64,i64) -> i64 functions, no start,
and a fixed inactive table, memory and immutable global. Validation checks
section uniqueness and counts. Remaining sections cannot change the straight
line body when successful instantiation is assumed. -/
def resolve (module : Bytes) (name : String) : Option Bytes := do
  guard (module.take 8 = [0,97,115,109,1,0,0,0])
  let (types, rest) ← sectionOf 1 (module.drop 8)
  guard (types = [1,0x60,2,0x7e,0x7e,1,0x7e])
  let (n :: fs, rest) ← sectionOf 3 rest | none
  guard (n < 128 ∧ fs = List.replicate n 0)
  let (table, rest) ← sectionOf 4 rest
  guard (table = [1,0x70,1,1,1])
  let (memory, rest) ← sectionOf 5 rest
  guard (memory = [1,0,16])
  let (globals, rest) ← sectionOf 6 rest
  guard (globals = [1,0x7f,0,0x41,0x80,0x80,0xc0,0,0x0b])
  let (count :: exports, rest) ← sectionOf 7 rest | none
  guard (count < 128)
  let i ← entry (name.toUTF8.data.toList.map UInt8.toNat) count exports
  let (num :: code, _) ← sectionOf 10 rest | none
  guard (num = n ∧ i < n)
  let body ← nthBody i code
  guard (body.take prefixCode.length = prefixCode)
  let after := body.drop prefixCode.length
  let k := after.length - 4
  guard (after.drop k = [0x0f,0x0b,0,0x0b])
  pure (after.take k)

/-- Symbolic i64 execution for canonical inputs after the two wrapper tag
checks. The two five-byte signed immediates are -4294967292 and -4294967296.
An instruction crossing the end of the body cannot consume a return byte. -/
def compute (a b : Word) (stack : List Value) : Bytes → Option Word
  | [] => match stack with | [i64 r] => some r | _ => none
  | 0x20 :: 0 :: bs => compute a b (i64 a :: stack) bs
  | 0x20 :: 1 :: bs => compute a b (i64 b :: stack) bs
  | 0x22 :: i :: bs =>
    match i, stack with
    | 0, i64 x :: _ => compute x b stack bs
    | 1, i64 x :: _ => compute a x stack bs
    | _, _ => none
  | 0x42 :: 0x84 :: 0x80 :: 0x80 :: 0x80 :: 0x70 :: bs =>
    compute a b (i64 ((BitVec.allOnes 64 <<< 32) ||| 4) :: stack) bs
  | 0x42 :: 0x80 :: 0x80 :: 0x80 :: 0x80 :: 0x70 :: bs =>
    compute a b (i64 (BitVec.allOnes 64 <<< 32) :: stack) bs
  | 0x42 :: 4 :: bs => compute a b (i64 4 :: stack) bs
  | 0x42 :: 32 :: bs => compute a b (i64 32 :: stack) bs
  | op :: bs =>
    match op, stack with
    | 0x1b, i32 c :: i64 y :: i64 x :: xs =>
      compute a b (i64 (if c = 0 then y else x) :: xs) bs
    | 0x54, i64 y :: i64 x :: xs => compute a b (i32 (if x < y then 1 else 0) :: xs) bs
    | 0x56, i64 y :: i64 x :: xs => compute a b (i32 (if y < x then 1 else 0) :: xs) bs
    | 0x83, i64 y :: i64 x :: xs => compute a b (i64 (x &&& y) :: xs) bs
    | 0x84, i64 y :: i64 x :: xs => compute a b (i64 (x ||| y) :: xs) bs
    | 0x85, i64 y :: i64 x :: xs => compute a b (i64 (x ^^^ y) :: xs) bs
    | 0x86, i64 y :: i64 x :: xs => compute a b (i64 (x <<< (y.toNat % 64)) :: xs) bs
    | 0x88, i64 y :: i64 x :: xs => compute a b (i64 (x >>> (y.toNat % 64)) :: xs) bs
    | _, _ => none

def invoke (module : Bytes) (name : String) (x y : Word) : Option Word := do
  let code ← resolve module name
  guard (x &&& 255 = 4 ∧ y &&& 255 = 4)
  compute x y [] code

theorem dispatch {module : Bytes} {name : String} {code : Bytes}
    (found : resolve module name = some code) (x y : U32) :
    invoke module name (encode x) (encode y) = compute (encode x) (encode y) [] code := by
  unfold invoke
  rw [found, tag_ok, tag_ok]
  rfl

theorem four_high {i : Nat} (h : ¬ i < 32) : (4 : Word).getLsbD i = false := by
  rw [show (4 : Word) = (4#8).setWidth 64 by rfl]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge (4#8) i (by omega)]
  simp

end Translation
#assert_module_standard_axioms
