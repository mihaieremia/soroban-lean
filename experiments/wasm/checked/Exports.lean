import SorobanLean.Wasm.CheckedArithmetic

namespace CheckedExports
open SorobanLean.Wasm.CheckedArithmetic Value

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open Lean Elab Term in
elab "checkedBytes" env:str : term => do
  let some file ← IO.getEnv env.getString | throwError "use replay.sh to supply both modules"
  let bytes ← IO.FS.readBinFile file
  return toExpr (bytes.data.toList.map UInt8.toNat)

def quota : Bytes := checkedBytes "SRBL_MIN_WASM"
def formula : Bytes := checkedBytes "SRBL_ADD_WASM"

inductive Shape where
  | minimum
  | addition

/-- Exact Wasm module layouts up to the two tag checks. Both have a
    single exported function allowed at index zero with (i64,i64) → i64,
    no start and no imports. Additional functions in the second layout
    are only reachable beyond the observed overflow branch. -/
def header (kind : Shape) : Bytes :=
  let wasm := [0,97,115,109,1,0,0,0]
  let sig := [0x60,2,0x7e,0x7e,1,0x7e]
  let common := [4,5,1,0x70,1,1,1,5,3,1,0]
  let base := [0x41,0x80,0x80,0xc0,0,0x0b]
  let exports := [7,24,3,6] ++ "memory".toList.map Char.toNat ++
    [2,0,7] ++ "allowed".toList.map Char.toNat ++ [0,0,1,95,3]
  match kind with
  | .minimum => wasm ++ [1,7,1] ++ sig ++ [3,2,1,0] ++ common ++
      [16,6,9,1,0x7f,0] ++ base ++ exports ++ [0,10,57,1,55,0,2,64]
  | .addition => wasm ++ [1,17,3] ++ sig ++
      [0x60,1,0x7f,0,0x60,3,0x7f,0x7f,0x7f,0,3,5,4,0,1,2,1] ++ common ++
      [17,6,17,2,0x7f,1] ++ base ++ [0x7f,0,0x41,0x9c,0x80,0xc0,0,0x0b] ++ exports ++
      [1,10,188,1,4,90,1,2,0x7f,2,64,2,64]

structure Program where
  first : Bytes
  second : Bytes
  selectMin : Bytes
  addition : Option Bytes
  finish : Bytes

/-- Extract the executed straight-line regions, checking the framing
    bytes for br_if, return, end, unreachable and the overflow target.
    replay.sh validates and pins the rest of each module. -/
def decode (kind : Shape) (bytes : Bytes) : Option Program := do
  let h := header kind
  guard (bytes.take h.length = h)
  let code := bytes.drop h.length
  guard ((code.drop 9).take 2 = [0x0d,0] ∧ (code.drop 20).take 2 = [0x0d,0])
  let p := Program.mk (code.take 9) ((code.drop 11).take 9) ((code.drop 22).take 20)
  let tail := code.drop 42
  match kind with
  | .minimum =>
    guard ((tail.drop 6).take 4 = [0x0f,0x0b,0,0x0b])
    return p none (tail.take 6)
  | .addition =>
    guard ((tail.drop 12).take 2 = [0x0d,1])
    guard ((tail.drop 23).take 18 =
      [0x0f,0x0b,0,0x0b,0x41,0x8c,0x80,0xc0,0x80,0,0x10,0x83,0x80,0x80,0x80,0,0,0x0b])
    return p (some (tail.take 12)) ((tail.drop 14).take 9)

theorem minimum_decoded :
    decode .minimum quota = some ⟨tagTest 0, tagTest 1, chooseMin, none, pack⟩ := by rfl
theorem addition_decoded :
    decode .addition formula = some ⟨tagTest 0, tagTest 1, chooseMin, some checkSum, packSum⟩ := by rfl

inductive Observation where
  | returned (result : Word)
  | tagTrap
  | overflowBranch

/-- Execute through the first outward branch or a return. Each conditional
    branch consumes exactly one flag and leaves an empty stack. -/
def stepTest (s : Frame) (code : Bytes) : Option (U32 × Frame) := do
  let t ← run s code
  let [i32 flag] := t.stack | none
  return (flag, {t with stack := []})

def finish (s : Frame) (code : Bytes) : Option Observation := do
  let t ← run s code
  let [i64 x] := t.stack | none
  return .returned x

def execute (p : Program) (x y : Word) : Option Observation := do
  let (f, s) ← stepTest {x, y} p.first
  if f ≠ 0 then return .tagTrap
  let (g, t) ← stepTest s p.second
  if g ≠ 0 then return .tagTrap
  let u ← run t p.selectMin
  match p.addition with
  | none => finish u p.finish
  | some code =>
    let (flag, v) ← stepTest u code
    if flag ≠ 0 then return .overflowBranch
    finish v p.finish

def invoke (kind : Shape) (bytes : Bytes) (x y : Word) : Option Observation := do
  let p ← decode kind bytes
  execute p x y

theorem first_ok (a b : U32) :
    stepTest {x := encode a, y := encode b} (tagTest 0) =
      some (0, {x := encode a, y := encode b}) := by
  change some ((if encode a &&& 255 = 4 then 0 else 1 : U32), Frame.mk (encode a) (encode b) 0 0 []) = _
  rw [tag_ok, ite_eq_left rfl]

theorem second_ok (a b : U32) :
    stepTest {x := encode a, y := encode b} (tagTest 1) =
      some (0, {x := encode a, y := encode b}) := by
  change some ((if encode b &&& 255 = 4 then 0 else 1 : U32), Frame.mk (encode a) (encode b) 0 0 []) = _
  rw [tag_ok, ite_eq_left rfl]

theorem quota_correct (demand limit : U32) :
    invoke .minimum quota (encode demand) (encode limit) =
      some (.returned (encode (min demand limit))) := by
  simp only [invoke, minimum_decoded, Bind.bind, Option.bind, execute,
    first_ok, second_ok, ne_eq, not_true_eq_false, ↓reduceIte, min_correct]
  rfl

theorem addition_correct (demand limit : U32) :
    invoke .addition formula (encode demand) (encode limit) =
      some (if 2^32 ≤ (min demand limit).toNat + demand.toNat then .overflowBranch
            else .returned (encode (min demand limit + demand))) := by
  simp only [invoke, addition_decoded, Bind.bind, Option.bind, execute,
    first_ok, second_ok, ne_eq, not_true_eq_false, ↓reduceIte, min_correct]
  unfold stepTest
  rw [sum_correct]
  by_cases h : 2^32 ≤ (min demand limit).toNat + demand.toNat <;> simp only [h, ↓reduceIte] <;> rfl

theorem changed_export : decode .minimum (quota.set 0x39 0) = none := by rfl
theorem changed_target : decode .addition (formula.set 0x9e 0) = none := by rfl
theorem unsupported_op : invoke .addition (formula.set 0x97 0x6c) (encode 1) (encode 2) = none := by rfl
theorem wrong_tag : invoke .minimum quota (encode 1) 0 = some .tagTrap := by rfl
theorem overflow : invoke .addition formula (encode 4294967295) (encode 1) =
    some .overflowBranch := by rfl
theorem upper_boundary : invoke .addition formula (encode 4294967295) (encode 0) =
    some (.returned (encode 4294967295)) := by rfl

end CheckedExports
#assert_module_standard_axioms
