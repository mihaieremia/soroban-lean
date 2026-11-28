import CreditProof.Artifact
import SorobanLean.Wasm.Eval
import SorobanLean.Wasm.Quote
import SorobanLean.Wasm.Artifact
import SorobanLean.Host.GuestU64

namespace CreditProof.WasmProof

open SorobanLean.Wasm
open SorobanLean.Host

def credit (core : Module) (balance amount : BitVec 64) : Except Trap (BitVec 64) :=
  GuestU64.runExport core "credit" #[balance, amount] 100

private def firstObject : BitVec 64 := BitVec.ofNat 64 (2^56)
private def lastInline : BitVec 64 := firstObject - 1
private def maxU64 : BitVec 64 := BitVec.ofNat 64 (2^64 - 1)

def cases : List (BitVec 64 × BitVec 64 × Except Trap (BitVec 64)) :=
  [(0, 0, .ok 0),
   (19, 23, .ok 42),
   (lastInline, 0, .ok lastInline),
   (lastInline, 1, .ok firstObject),
   (firstObject, 0, .ok firstObject),
   (0, firstObject, .ok firstObject),
   (firstObject, firstObject, .ok (firstObject + firstObject)),
   (maxU64, 0, .ok maxU64),
   (maxU64, 1, .error .unreachable),
   (maxU64, maxU64, .error .unreachable)]

-- These executions may write linear memory but do not read its bytes.
-- Preserve its representation and compute sizes without allocating a list of bytes.
private theorem replicateExists (count : Nat) (byte : BitVec 8) :
    ∃ memory : Array (BitVec 8), memory = Array.replicate count byte := ⟨_, rfl⟩

@[local cbv_opaque]
private noncomputable def repeatedBytes (count : Nat) (byte : BitVec 8) : Array (BitVec 8) :=
  Classical.choose (replicateExists count byte)

@[local cbv_opaque]
private def setByte (bytes : Array (BitVec 8)) (index : Nat) (byte : BitVec 8) :
    Array (BitVec 8) :=
  bytes.setIfInBounds index byte

@[local cbv_eval]
private theorem reduceReplicate (count : Nat) (byte : BitVec 8) :
    Array.replicate count byte = repeatedBytes count byte := (Classical.choose_spec (replicateExists count byte)).symm

@[local cbv_eval]
private theorem reduceSet (bytes : Array (BitVec 8)) (index : Nat) (byte : BitVec 8) :
    bytes.setIfInBounds index byte = setByte bytes index byte := rfl

@[local cbv_eval]
private theorem repeatedBytesSize (count : Nat) (byte : BitVec 8) :
    (repeatedBytes count byte).size = count := by rw [← reduceReplicate]; exact Array.size_replicate

@[local cbv_eval]
private theorem setByteSize (bytes : Array (BitVec 8)) (index : Nat) (byte : BitVec 8) :
    (setByte bytes index byte).size = bytes.size := Array.size_setIfInBounds

@[local cbv_opaque]
private def writeBytes (bytes : Memory.LinearMemory) (start : Nat) (contents : List Memory.Byte) :
    Memory.LinearMemory := Memory.writeBytes bytes start contents

@[local cbv_eval]
private theorem reduceWrite (bytes : Memory.LinearMemory) (start : Nat) (contents : List Memory.Byte) :
    Memory.writeBytes bytes start contents = writeBytes bytes start contents := rfl

@[local cbv_eval]
private theorem writeBytesSize (bytes : Memory.LinearMemory) (start : Nat) (contents : List Memory.Byte) :
    (writeBytes bytes start contents).size = bytes.size := Memory.writeBytes_size bytes start contents

set_option maxRecDepth 8192 in
def_wasm_module compiledModule for CreditProof.Artifact.bytes

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 2000000 in
private theorem decoded : Binary.decode CreditProof.Artifact.bytes = .ok compiledModule := by
  cbv

set_option maxRecDepth 8192 in
private theorem validated : Validate.validate compiledModule = .ok () := by cbv

set_option maxRecDepth 8192 in
private theorem compatible : SorobanMeta.check compiledModule 30 = .ok ⟨29, 0⟩ := by cbv

private def resultMatches (actual expected : Except Trap (BitVec 64)) : Bool :=
  match actual, expected with
  | .ok actual, .ok expected => actual == expected
  | .error actual, .error expected => decide (actual = expected)
  | _, _ => false

private theorem matches_sound {actual expected : Except Trap (BitVec 64)}
    (matched : resultMatches actual expected = true) : actual = expected := by
  cases actual <;> cases expected <;> simp_all [resultMatches]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option cbv.maxSteps 2000000 in
private theorem casesChecked :
    cases.all (fun (balance, amount, result) => resultMatches (credit compiledModule balance amount) result)
      = true := by cbv

/-- The compiled checked-credit export handles immediate and object U64 inputs,
    the first object-valued sum, and overflow traps in the Lean Wasm model. -/
theorem credit_cases : Artifact.Satisfies CreditProof.Artifact.bytes 30
    (fun core => ∀ (c : BitVec 64 × BitVec 64 × Except Trap (BitVec 64)), c ∈ cases →
      credit core c.1 c.2.1 = c.2.2) := by
  refine ⟨⟨compiledModule, ⟨29, 0⟩, decoded, validated, compatible⟩, ?_⟩
  intro ⟨balance, amount, expected⟩ member
  have passed := List.all_eq_true.mp casesChecked _ member
  exact matches_sound passed

section ObjectInputs

private structure Pair where
  balance : BitVec 64
  amount : BitVec 64
  balanceObject : GuestU64.smallMaxExclusive ≤ balance.toNat
  amountObject : GuestU64.smallMaxExclusive ≤ amount.toNat

@[local cbv_opaque]
private def balance (p : Pair) : BitVec 64 := p.balance

@[local cbv_opaque]
private def amount (p : Pair) : BitVec 64 := p.amount

@[local cbv_opaque]
private def total (p : Pair) : BitVec 64 := amount p + balance p

@[local cbv_eval]
private theorem encodeBalance (p : Pair) :
    GuestU64.encode #[] (balance p) = .ok (64, #[balance p]) := by
  unfold GuestU64.encode
  have h : ¬ (balance p).toNat < GuestU64.smallMaxExclusive := Nat.not_lt.mpr p.balanceObject
  rw [ite_eq_right h] <;> rfl

@[local cbv_eval]
private theorem encodeAmount (p : Pair) :
    GuestU64.encode #[balance p] (amount p) = .ok (8589934656, #[balance p, amount p]) := by
  unfold GuestU64.encode
  have h : ¬ (amount p).toNat < GuestU64.smallMaxExclusive := Nat.not_lt.mpr p.amountObject
  rw [ite_eq_right h]
  cbv

@[local cbv_eval]
private theorem addOperands (p : Pair) (tail : List Value) :
    Operands.evalNumeric (.bin .i64 .add) (.i64 (balance p) :: .i64 (amount p) :: tail) =
    .ok (.i64 (total p) :: tail) := rfl

private theorem geSuccess (p : Pair) (fits : (amount p).toNat + (balance p).toNat < 2^64) :
    Integer.evalRel .geU (total p) (amount p) = 1#32 := by
  have h : (amount p).ule (total p) = true := by
    simp [total, BitVec.ule, BitVec.toNat_add, Nat.mod_eq_of_lt fits]
  simp [Integer.evalRel, h]

private theorem ltSuccess (p : Pair) (fits : (amount p).toNat + (balance p).toNat < 2^64) :
    Integer.evalRel .ltU (total p) 72057594037927936#64 = 0#32 := by
  have hAmount : 72057594037927936 ≤ (amount p).toNat := p.amountObject
  have h : (total p).ult 72057594037927936#64 = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not]
    rw [total, BitVec.toNat_add, Nat.mod_eq_of_lt fits]
    have word : (72057594037927936#64).toNat = 72057594037927936 := rfl
    rw [word]
    omega
  simp [Integer.evalRel, h]

private theorem geOverflow (p : Pair) (overflow : 2^64 ≤ (amount p).toNat + (balance p).toNat) :
    Integer.evalRel .geU (total p) (amount p) = 0#32 := by
  have b := (balance p).isLt
  have a := (amount p).isLt
  have bound : (amount p).toNat + (balance p).toNat - 2^64 < 2^64 := by omega
  have h : (amount p).ule (total p) = false := by
    apply Bool.eq_false_of_ne_true
    simp only [BitVec.ule, decide_eq_true_eq, total, BitVec.toNat_add, Nat.mod_eq_sub_mod overflow,
      Nat.mod_eq_of_lt bound]
    omega
  simp [Integer.evalRel, h]

open Lean Meta Sym in
local cbv_simproc cbv_eval symbolicRel (Integer.evalRel _ _ _) := fun e => do
  if !e.hasFVar then return .rfl
  for decl in ← getLCtx do
    let_expr Eq _ lhs rhs := decl.type | continue
    if lhs.isAppOf ``Integer.evalRel && (← Sym.isDefEqI lhs e) then
      return .step (← Sym.shareCommon rhs) decl.toExpr (contextDependent := true)
  return .rfl (done := true) (contextDependent := true)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
set_option pp.maxSteps 1000 in
private theorem both_objects (p : Pair) (fits : (amount p).toNat + (balance p).toNat < 2^64) :
    credit compiledModule (balance p) (amount p) = .ok (total p) := by
  have ge := geSuccess p fits
  have lt := ltSuccess p fits
  cbv

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
private theorem both_objects_overflow (p : Pair) (overflow : 2^64 ≤ (amount p).toNat + (balance p).toNat) :
    credit compiledModule (balance p) (amount p) = .error .unreachable := by
  have ge := geOverflow p overflow
  cbv

/-- With two object-valued U64 inputs, the compiled export returns the exact sum
    when it fits in U64 and traps on overflow in the Lean Wasm model. -/
theorem credit_objects : Artifact.Satisfies CreditProof.Artifact.bytes 30
    (fun core => ∀ x y : BitVec 64,
      GuestU64.smallMaxExclusive ≤ x.toNat → GuestU64.smallMaxExclusive ≤ y.toNat →
      credit core x y =
        if x.toNat + y.toNat < 2^64 then .ok (x + y) else .error .unreachable) := by
  refine ⟨⟨compiledModule, ⟨29, 0⟩, decoded, validated, compatible⟩, ?_⟩
  intro x y objectX objectY
  change credit compiledModule x y = _
  let inputs : Pair := ⟨x, y, objectX, objectY⟩
  by_cases fits : x.toNat + y.toNat < 2^64
  · rw [ite_eq_left fits]
    have sumFits : (amount inputs).toNat + (balance inputs).toNat < 2^64 := by
      change y.toNat + x.toNat < 2^64
      omega
    have executed := both_objects inputs sumFits
    change credit compiledModule x y = .ok (y + x) at executed
    simpa only [BitVec.add_comm y x] using executed
  · rw [ite_eq_right fits]
    have overflow : 2^64 ≤ (amount inputs).toNat + (balance inputs).toNat := by
      change 2^64 ≤ y.toNat + x.toNat
      omega
    exact both_objects_overflow inputs overflow

end ObjectInputs

end CreditProof.WasmProof
