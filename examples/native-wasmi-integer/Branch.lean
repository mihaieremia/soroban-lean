import NativeWasmi.Dispatch

namespace NativeWasmi.Branch

open SorobanLean.Wasm
open NativeWasmi.Dispatch (Stack encodeWord word32)

inductive Instruction where
  | brAdjustIfNez (offset : BitVec 32)
  | returnParam (drop keep : BitVec 16)
  | other

structure State where
  ip : Nat
  stack : Stack

/-- Read and copy the single kept value, then move the stack cursor.
Live slots are top-first; vacated slots enter spare in memory order. -/
def adjustOne (stack : Stack) (drop : Nat) : Option Stack := do
  let kept :: _ := stack.live | none
  if drop = 0 then
    some stack
  else if drop < stack.live.length then
    let copied := stack.live.set drop kept
    some ⟨copied.drop drop, (copied.take drop).reverse ++ stack.spare⟩
  else
    none

/-- The admitted visitor uses the 'Return' instruction word as a parameter.
Indices in the instruction array abstract the native pointer arithmetic. -/
def step (code : Array Instruction) (state : State) : Option State := do
  let .brAdjustIfNez offset ← code[state.ip]? | none
  let (condition, popped) ← state.stack.pop
  if condition = 0 then
    if state.ip + 2 < code.size then some ⟨state.ip + 2, popped⟩ else none
  else
    let .returnParam drop keep ← code[state.ip + 1]? | none
    if keep ≠ 1 then none else
      let dest := (state.ip : Int) + offset.toInt
      if 0 ≤ dest ∧ dest.toNat < code.size then
        let stack ← adjustOne popped drop.toNat
        some ⟨dest.toNat, stack⟩
      else
        none

/-- Wasmi subtracts the unsigned instruction indices in i64, then narrows
the displacement to signed i32. The full subtraction fits in i64. -/
def offsetFrom (src dst : BitVec 32) : Option (BitVec 32) :=
  let displacement := (dst.toNat : Int) - (src.toNat : Int)
  if -(2 ^ 31 : Int) ≤ displacement ∧ displacement < (2 ^ 31 : Int) then
    some (BitVec.ofInt 32 displacement)
  else
    none

theorem offset_destination (src dst offset : BitVec 32)
    (resolved : offsetFrom src dst = some offset) :
    (src.toNat : Int) + offset.toInt = (dst.toNat : Int) := by
  simp only [offsetFrom] at resolved
  split at resolved
  next range =>
    have eq := Option.some.inj resolved
    rw [← eq, BitVec.toInt_ofInt_eq_self (by decide : 0 < 32)]
    · omega
    · exact range.1
    · exact range.2
  next => contradiction

theorem word32_zero (condition : BitVec 32) :
    word32 condition = 0 ↔ condition = 0 := by
  constructor
  · intro h
    simpa [word32] using congrArg (fun x : BitVec 64 => x.truncate 32) h
  · rintro rfl
    decide

theorem adjustOne_sound (kept : BitVec 64) (discarded base spare : List (BitVec 64))
    (positive : 0 < discarded.length) :
    adjustOne ⟨kept :: discarded ++ base, spare⟩ discarded.length =
      some ⟨kept :: base, ((kept :: discarded).take discarded.length).reverse ++ spare⟩ := by
  have capacity : discarded.length < (kept :: discarded ++ base).length := by simp
  have beforeEnd : discarded.length ≤ (kept :: discarded).length := by simp
  have remove : (kept :: discarded ++ base).drop discarded.length =
      (kept :: discarded).drop discarded.length ++ base := by
    exact List.drop_append_of_le_length beforeEnd
  have last : ((kept :: discarded).drop discarded.length).length = 1 := by simp
  have replaceLast : (((kept :: discarded).drop discarded.length).set 0 kept) = [kept] := by
    obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp last
    simp [hv]
  change (if discarded.length = 0 then _ else if discarded.length <
    (kept :: discarded ++ base).length then _ else none) = _
  simp only [Nat.ne_of_gt positive, ite_false, capacity, ite_true]
  rw [List.take_set_of_le (Nat.le_refl _), List.drop_set, Nat.sub_self, remove,
    List.set_append_left _ _ (by omega), replaceLast]
  rw [List.take_append_of_le_length beforeEnd]
  simp

def encodeValue : Value → BitVec 64
  | .i32 bits => encodeWord .i32 bits
  | .i64 bits => encodeWord .i64 bits

theorem drop_count (condition kept : Value) (discarded base : List Value) :
    (condition :: kept :: discarded ++ base).length - 1 - base.length - 1 = discarded.length := by
  simp only [List.length_cons, List.length_append]
  omega

/-- Both executions consume the i32 condition. On a taken branch Wasmi
keeps the result above the target base and moves to the resolved label
address. The corresponding Lean step installs that label's continuation.
The code array and VM continuation must already describe the same label. -/
theorem branch_to_block (m : Module) (host : VM.Host σ) (limits : VM.LimitsConfig)
    (state : VM.State σ) (depth : Nat) (rest : List Instr) (target : VM.Label)
    (outer : List VM.Label) (condition : BitVec 32) (kept : Value) (discarded : List Value)
    (spare : List (BitVec 64)) (code : Array Instruction) (src dst offset : BitVec 32)
    (drop : BitVec 16) (continuationAt : Nat → List Instr)
    (selected : state.frame.labels.drop depth = target :: outer)
    (block : target.kind = .block)
    (result : target.result = some kept.type)
    (stack : state.frame.stack = .i32 condition :: kept :: discarded ++ target.base)
    (positive : 0 < discarded.length)
    (dropEncoded : drop.toNat = state.frame.stack.length - 1 - target.base.length - 1)
    (offsetResolved : offsetFrom src dst = some offset)
    (op : code[src.toNat]? = some (.brAdjustIfNez offset))
    (param : code[src.toNat + 1]? = some (.returnParam drop 1))
    (destinationInCode : dst.toNat < code.size)
    (fallthroughInCode : src.toNat + 2 < code.size)
    (labelCode : continuationAt dst.toNat = target.continuation)
    (fallthroughCode : continuationAt (src.toNat + 2) = rest) :
    let before := { state with frame := { state.frame with code := .brIf depth :: rest } }
    let nativeBefore := State.mk src.toNat ⟨state.frame.stack.map encodeValue, spare⟩
    let vmAfter := if condition = 0 then
      { state with frame := { state.frame with
        stack := kept :: discarded ++ target.base, code := rest } }
    else
      { state with frame := { state.frame with
        stack := kept :: target.base, labels := outer, code := target.continuation } }
    let nativeSpare := if condition = 0 then word32 condition :: spare
      else ((encodeValue kept :: discarded.map encodeValue).take discarded.length).reverse ++
        word32 condition :: spare
    let nextIp := if condition = 0 then src.toNat + 2 else dst.toNat
    VM.step m host limits before = .next vmAfter ∧
      step code nativeBefore = some ⟨nextIp, ⟨vmAfter.frame.stack.map encodeValue, nativeSpare⟩⟩ ∧
      continuationAt nextIp = vmAfter.frame.code := by
  have dropCount : drop.toNat = discarded.length := by
    rw [dropEncoded, stack, drop_count]
  have resolved := offset_destination src dst offset offsetResolved
  have adjustment := adjustOne_sound (encodeValue kept) (discarded.map encodeValue)
    (target.base.map encodeValue) (word32 condition :: spare) (by simpa using positive)
  simp [word32] at adjustment
  dsimp only
  rw [VM.branch_if_step]
  by_cases zero : condition = 0
  · simp [stack, zero, step, op, Stack.pop, encodeValue, encodeWord, fallthroughInCode, fallthroughCode]
  · have wordNonzero : condition.setWidth 64 ≠ 0 := fun h => zero ((word32_zero condition).1 h)
    simp only [stack, List.cons_append, zero, ite_false]
    have branch := VM.branch_to_block m host limits
      { state with frame := { state.frame with stack := kept :: discarded ++ target.base } }
      depth rest target outer selected block
    simp [result] at branch
    constructor
    · simp [branch]
    · constructor
      · simp only [List.map_cons, List.map_append]
        change step code ⟨src.toNat, ⟨word32 condition :: encodeValue kept :: _, spare⟩⟩ = _
        simp [step, op, Stack.pop, param, resolved, dropCount, destinationInCode, adjustment]
        intro isZero
        exact (wordNonzero isZero).elim
      · exact labelCode

end NativeWasmi.Branch
