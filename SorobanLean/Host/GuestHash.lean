import SorobanLean.Host.GuestObjects
import SorobanLean.Host.Keccak256
import SorobanLean.Host.Sha256

namespace SorobanLean.Host.GuestHash

open SorobanLean.Wasm
open GuestObjects (Table Word)

inductive Algorithm where
  | sha256 | keccak256

def Algorithm.digest : Algorithm → ByteArray → ByteArray
  | .sha256 => Sha256.digest
  | .keccak256 => Keccak256.digest

@[simp] theorem digest_size (algorithm : Algorithm) (input : ByteArray) :
    (algorithm.digest input).size = 32 := by
  cases algorithm <;> simp [Algorithm.digest, Sha256.digest_size, Keccak256.digest_size]

def operation (imported : Import) : Option Algorithm :=
  match imported.moduleName, imported.fieldName with
  | "c", "_" => some .sha256
  | "c", "1" => some .keccak256
  | _, _ => none

def supports (imported : Import) : Bool := (operation imported).isSome

def linkImport (wasm : Module) (imported : Import) : Except Trap Unit := do
  unless supports imported do throw .unsupportedImport
  let some signature := wasm.types[imported.typeIndex]? | throw .badIndex
  unless signature.params == #[.i64] && signature.result == some .i64 do throw .typeMismatch

private def execute (table : Table) (algorithm : Algorithm) :
    List Wasm.Value → Except Trap (Word × Table)
  | [.i64 wire] => do
    let bytes ← GuestObjects.readBytesArgument table wire
    GuestObjects.alloc table (.bytes (algorithm.digest bytes))
  | _ => .error .typeMismatch

def invoke : VM.Host Table := fun imported args memory table =>
  let result : Except Trap (Word × Table) := match operation imported with
    | none => .error .unsupportedImport
    | some algorithm => execute table algorithm args.toList
  match result with
  | .error error => { result := .error error, memory, state := table }
  | .ok (wire, next) => { result := .ok (some (.i64 wire)), memory, state := next }

theorem digest_wire (imported : Import) (table : Table) (memory : Option MemoryState)
    (algorithm : Algorithm) (wire : Word) (input : ByteArray)
    (selected : operation imported = some algorithm)
    (read : GuestObjects.readBytesArgument table wire = .ok input)
    (capacity : table.size < 2^31) :
    invoke imported #[.i64 wire] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 72)))
        memory
        state := table.push (.bytes (algorithm.digest input)) } := by
  simp [invoke, execute, selected, read, GuestObjects.alloc, capacity, GuestObjects.Object.tag,
    Bind.bind, Except.bind]

theorem sha256_wire (table : Table) (memory : Option MemoryState)
    (wire : Word) (input : ByteArray)
    (read : GuestObjects.readBytesArgument table wire = .ok input)
    (capacity : table.size < 2^31) :
    invoke ⟨"c", "_", 0⟩ #[.i64 wire] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 72)))
        memory
        state := table.push (.bytes (Sha256.digest input)) } :=
  digest_wire _ table memory .sha256 wire input rfl read capacity

theorem keccak256_wire (table : Table) (memory : Option MemoryState)
    (wire : Word) (input : ByteArray)
    (read : GuestObjects.readBytesArgument table wire = .ok input)
    (capacity : table.size < 2^31) :
    invoke ⟨"c", "1", 0⟩ #[.i64 wire] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 72)))
        memory
        state := table.push (.bytes (Keccak256.digest input)) } :=
  digest_wire _ table memory .keccak256 wire input rfl read capacity

theorem invalid_input_keeps_state (imported : Import) (table : Table) (memory : Option MemoryState)
    (algorithm : Algorithm) (wire : Word) (trap : Trap)
    (selected : operation imported = some algorithm)
    (read : GuestObjects.readBytesArgument table wire = .error trap) :
    invoke imported #[.i64 wire] memory table = { result := .error trap, memory, state := table } := by
  simp [invoke, execute, selected, read, Bind.bind, Except.bind]

end SorobanLean.Host.GuestHash
