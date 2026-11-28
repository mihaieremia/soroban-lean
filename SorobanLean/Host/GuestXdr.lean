import SorobanLean.Host.GuestInt256
import SorobanLean.Host.ScValDecode
import SorobanLean.Host.ScValEncode

namespace SorobanLean.Host.GuestXdr

open SorobanLean.Wasm
open GuestObjects (Table Word)

private inductive Operation where
  | serialize | deserialize

private def operation (imported : Import) : Option Operation :=
  match imported.moduleName, imported.fieldName with
  | "b", "_" => some .serialize
  | "b", "0" => some .deserialize
  | _, _ => none

def supports (imported : Import) : Bool := (operation imported).isSome

def linkImport (wasm : Module) (imported : Import) : Except Trap Unit := do
  unless supports imported do throw .unsupportedImport
  let some signature := wasm.types[imported.typeIndex]? | throw .badIndex
  unless signature.params == #[.i64] && signature.result == some .i64 do throw .typeMismatch

def maxSerializedBytes : Nat := 32 * 1024 * 1024

def serialize (value : RuntimeVal) : Except Trap ByteArray :=
  let bytes := ScValEncode.encode value
  if bytes.size ≤ maxSerializedBytes then .ok bytes
  else .error (.hostError 7 5)

def errorTrap : ScValDecode.Error → Trap
  | .invalidInput => .hostError 8 2
  | .exceededLimit => .hostError 2 5
  | .unexpectedType => .hostError 8 8
  | .unexpectedAddressType => .hostError 4 8
  | .unsupportedType => .unsupportedValue

def deserialize (bytes : ByteArray) : Except Trap RuntimeVal :=
  (ScValDecode.decode bytes).mapError errorTrap

private def execute (table : Table) : Operation → List Wasm.Value → Except Trap (Word × Table)
  | .serialize, [.i64 wire] => do
    let value ← (GuestInt256.decode table wire).mapError fun _ => GuestObjects.invalidValue
    let bytes ← serialize value
    GuestObjects.alloc table (.bytes bytes)
  | .deserialize, [.i64 wire] => do
    let bytes ← (GuestObjects.readBytes table wire).mapError fun _ => GuestObjects.invalidValue
    let value ← deserialize bytes
    GuestInt256.encode table value
  | _, _ => .error .typeMismatch

def invoke : VM.Host Table := fun imported args memory table =>
  let result : Except Trap (Word × Table) := match operation imported with
    | none => .error .unsupportedImport
    | some op => execute table op args.toList
  match result with
  | .error error => { result := .error error, memory, state := table }
  | .ok (wire, next) => { result := .ok (some (.i64 wire)), memory, state := next }

theorem serialize_spec (value : RuntimeVal) (bytes : ByteArray) :
    serialize value = .ok bytes ↔
      (ScValEncode.encode value).size ≤ maxSerializedBytes ∧ bytes = ScValEncode.encode value := by
  by_cases fits : (ScValEncode.encode value).size ≤ maxSerializedBytes <;>
    simp [serialize, fits, eq_comm]

theorem serialize_limit (value : RuntimeVal)
    (outside : maxSerializedBytes < (ScValEncode.encode value).size) :
    serialize value = .error (.hostError 7 5) := by
  simp [serialize, Nat.not_le_of_gt outside]

theorem serialize_wire (table : Table) (memory : Option MemoryState)
    (wire : Word) (value : RuntimeVal) (bytes : ByteArray)
    (decoded : GuestInt256.decode table wire = .ok value)
    (serialized : serialize value = .ok bytes) (capacity : table.size < 2^31) :
    invoke ⟨"b", "_", 0⟩ #[.i64 wire] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 72)))
        memory
        state := table.push (.bytes bytes) } := by
  simp [invoke, operation, execute, decoded, serialized, GuestObjects.alloc,
    GuestObjects.Object.tag, capacity, Except.mapError, Bind.bind, Except.bind]

theorem deserialize_wire (table next : Table) (memory : Option MemoryState)
    (wire result : Word) (bytes : ByteArray) (value : RuntimeVal)
    (input : GuestObjects.readBytes table wire = .ok bytes)
    (parsed : ScValDecode.decode bytes = .ok value)
    (encoded : GuestInt256.encode table value = .ok (result, next)) :
    invoke ⟨"b", "0", 0⟩ #[.i64 wire] memory table =
      { result := .ok (some (.i64 result)), memory, state := next } := by
  simp [invoke, operation, execute, input, deserialize, parsed, encoded,
    Except.mapError, Bind.bind, Except.bind]

theorem deserialize_error_keeps_state (table : Table) (memory : Option MemoryState)
    (wire : Word) (bytes : ByteArray) (error : ScValDecode.Error)
    (input : GuestObjects.readBytes table wire = .ok bytes)
    (failed : ScValDecode.decode bytes = .error error) :
    invoke ⟨"b", "0", 0⟩ #[.i64 wire] memory table =
      { result := .error (errorTrap error), memory, state := table } := by
  simp [invoke, operation, execute, input, deserialize, failed, Except.mapError,
    Bind.bind, Except.bind]

end SorobanLean.Host.GuestXdr
