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

end CreditProof.WasmProof
