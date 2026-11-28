import SdkTypedVector.Artifact
import SorobanLean.Host.GuestVector
import SorobanLean.SDK.Vector
import SorobanLean.Wasm.Artifact
import SorobanLean.Wasm.Quote

namespace SdkTypedVector.WasmProof

open SorobanLean.Host
open SorobanLean.Wasm

def popFront (wasm : Module) (input : List RuntimeVal) : Except Trap RuntimeVal := do
  for imported in wasm.imports do
    GuestVector.linkImport wasm imported
  let (wire, table) ← GuestInt256.encode #[] (.vector input)
  let (result, next) ← VM.runExport wasm (GuestBytes.withVisibleMemory wasm GuestVector.invoke)
    table "pop_front" #[.i64 wire] 1000
  let some (.i64 returned) := result | throw .typeMismatch
  GuestInt256.decode next returned

def decodeU32 : RuntimeVal → Except Unit (BitVec 32)
  | .u32 value => .ok value
  | _ => .error ()

def status : Except Unit (Option (BitVec 32)) → BitVec 32 × BitVec 32
  | .ok none => (0, 0)
  | .ok (some value) => (1, value)
  | .error () => (2, 0)

def response (statusValue : BitVec 32 × BitVec 32) (remaining : List RuntimeVal) : RuntimeVal :=
  .vector [.u32 statusValue.1, .u32 statusValue.2, .vector remaining]

def inputs : List (List RuntimeVal) :=
  [[], [.u32 17], [.bool true, .u32 9], [.u32 0xffffffff, .bool true, .u32 1]]

set_option maxRecDepth 8192 in
def_wasm_module compiled for SdkTypedVector.Artifact.bytes

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 2000000 in
private theorem decoded : Binary.decode SdkTypedVector.Artifact.bytes = .ok compiled := by cbv

set_option maxRecDepth 8192 in
private theorem validated : Validate.validate compiled = .ok () := by cbv

set_option maxRecDepth 8192 in
private theorem compatible : SorobanMeta.check compiled 30 = .ok ⟨29, 0⟩ := by cbv

def agrees (wasm : Module) (input : List RuntimeVal) : Prop :=
  match SorobanLean.SDK.Vector.try_pop_front decodeU32 input with
  | .ok (result, remaining) => popFront wasm input = .ok (response (status result) remaining)
  | .error _ => False

-- Read only the addressed stack bytes during kernel replay.
private theorem replicateExists (count : Nat) (byte : Memory.Byte) :
    ∃ bytes : Memory.LinearMemory, bytes = Array.replicate count byte := ⟨_, rfl⟩

@[local cbv_opaque]
private noncomputable def repeated (count : Nat) (byte : Memory.Byte) : Memory.LinearMemory :=
  Classical.choose (replicateExists count byte)

@[local cbv_opaque]
private def setByte (memory : Memory.LinearMemory) (index : Nat) (byte : Memory.Byte) :
    Memory.LinearMemory := memory.setIfInBounds index byte

@[local cbv_eval]
private theorem lowerReplicate (count : Nat) (byte : Memory.Byte) :
    Array.replicate count byte = repeated count byte := (Classical.choose_spec (replicateExists count byte)).symm

@[local cbv_eval]
private theorem lowerSet (memory : Memory.LinearMemory) (index : Nat) (byte : Memory.Byte) :
    memory.setIfInBounds index byte = setByte memory index byte := rfl

@[local cbv_eval]
private theorem repeatedSize (count : Nat) (byte : Memory.Byte) : (repeated count byte).size = count := by
  rw [← lowerReplicate, Array.size_replicate]

@[local cbv_eval]
private theorem setByteSize (memory : Memory.LinearMemory) (index : Nat) (byte : Memory.Byte) :
    (setByte memory index byte).size = memory.size := Array.size_setIfInBounds

@[local cbv_eval]
private theorem repeatedGet (count : Nat) (byte : Memory.Byte) (index : Nat) :
    (repeated count byte)[index]? = if index < count then some byte else none := by
  rw [← lowerReplicate, Array.getElem?_replicate]

@[local cbv_eval]
private theorem setByteGet (memory : Memory.LinearMemory) (index i : Nat) (byte : Memory.Byte) :
    (setByte memory index byte)[i]? =
      if index = i then if index < memory.size then some byte else none else memory[i]? :=
  Array.getElem?_setIfInBounds

@[local cbv_eval]
private theorem readBytesRange (memory : Memory.LinearMemory) (start count : Nat) :
    Memory.readBytes memory start count =
      (List.range (min (start + count) memory.size - start)).map
        (fun i => (memory[start + i]?).getD 0) := by
  apply List.ext_getElem?
  intro i
  rw [Memory.readBytes, Array.getElem?_toList, Array.getElem?_extract, List.getElem?_map]
  by_cases h : i < min (start + count) memory.size - start
  · rw [ite_eq_left h, List.getElem?_range h, Option.map_some]
    have bounds : start + i < memory.size := by omega
    simp only [Array.getElem?_eq_getElem bounds, Option.getD_some]
  · rw [ite_eq_right h, List.getElem?_eq_none (by simpa using Nat.not_lt.mp h)]
    rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 4000000 in
private theorem inputs_agree (input : List RuntimeVal) (member : input ∈ inputs) : agrees compiled input := by
  simp only [inputs, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> cbv

/-- The exact SDK export agrees with the typed vector model on empty input,
    conversion failure, and successful pop with a lazily typed remainder. -/
theorem wasm_agrees : Artifact.Satisfies SdkTypedVector.Artifact.bytes 30
    (fun wasm => ∀ input ∈ inputs, agrees wasm input) :=
  ⟨⟨compiled, ⟨29, 0⟩, decoded, validated, compatible⟩, inputs_agree⟩

end SdkTypedVector.WasmProof
