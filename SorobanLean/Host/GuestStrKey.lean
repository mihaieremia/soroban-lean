import SorobanLean.Host.GuestInt256
import SorobanLean.Host.StrKey

namespace SorobanLean.Host.GuestStrKey

open SorobanLean.Wasm
open GuestObjects (Object Table Word)

private inductive Operation where
  | decode | encode

private def operation (imported : Import) : Option Operation :=
  match imported.moduleName, imported.fieldName with
  | "a", "1" => some .decode
  | "a", "2" => some .encode
  | _, _ => none

def supports (imported : Import) : Bool := (operation imported).isSome

def linkImport (wasm : Module) (imported : Import) : Except Trap Unit := do
  unless supports imported do throw .unsupportedImport
  let some signature := wasm.types[imported.typeIndex]? | throw .badIndex
  unless signature.params == #[.i64] && signature.result == some .i64 do throw .typeMismatch

def addressObject : StrKey.Address → Object
  | .account key => .scalar (.address key)
  | .contract hash => .contractAddress hash

@[simp] theorem addressObject_tag (address : StrKey.Address) : (addressObject address).tag = 77 := by
  cases address <;> rfl

/-- Relative-to-absolute conversion uses the handle and tag and discards the guest's
    reserved bits before the host checks the translated object's integrity. -/
private def objectWire (wire : Word) : Word :=
  Value.packFields (Value.major wire) 0 (Value.rawTag wire)

@[simp] private theorem objectWire_reference (index : Nat) (tag : Value.Tag) :
    objectWire (GuestObjects.reference index tag) = GuestObjects.reference index tag := by
  simp [objectWire, GuestObjects.reference]

private def readInput (table : Table) (wire : Word) : Except Trap ByteArray := do
  if (Value.rawTag wire).isObject then
    match ← GuestObjects.lookup table (objectWire wire) with
    | .bytes bytes | .string bytes => return bytes
    | _ => throw GuestObjects.unexpectedType
  else
    let _ ← (GuestInt256.decode table wire).mapError fun _ => GuestObjects.invalidValue
    throw GuestObjects.unexpectedType

private def readAddress (table : Table) (wire : Word) : Except Trap StrKey.Address := do
  unless Value.rawTag wire == 77 do throw GuestObjects.invalidValue
  match ← GuestObjects.lookup table (objectWire wire) with
  | .scalar (.address key) => return .account key
  | .contractAddress hash => return .contract hash
  | _ => throw GuestObjects.invalidValue

private def execute (table : Table) : Operation → List Wasm.Value → Except Trap (Word × Table)
  | .decode, [.i64 wire] => do
    let bytes ← readInput table wire
    let some address := StrKey.decode bytes | throw GuestObjects.invalidValue
    GuestObjects.alloc table (addressObject address)
  | .encode, [.i64 wire] => do
    let address ← readAddress table wire
    GuestObjects.alloc table (.string (StrKey.encode address))
  | _, _ => .error .typeMismatch

def invoke : VM.Host Table := fun imported args memory table =>
  let result : Except Trap (Word × Table) := match operation imported with
    | none => .error .unsupportedImport
    | some op => execute table op args.toList
  match result with
  | .error error => { result := .error error, memory, state := table }
  | .ok (wire, next) => { result := .ok (some (.i64 wire)), memory, state := next }

private theorem read_input_reference (table : Table) (index : Nat) (bytes : ByteArray)
    (fits : index < 2^31) (tag : Value.Tag)
    (found : (tag = 72 ∧ table[index]? = some (.bytes bytes)) ∨
      (tag = 73 ∧ table[index]? = some (.string bytes))) :
    readInput table (GuestObjects.reference index tag) = .ok bytes := by
  rcases found with ⟨rfl, found⟩ | ⟨rfl, found⟩ <;>
    simp [readInput, GuestObjects.lookup_reference table index _ fits, found, Value.Tag.isObject,
      GuestObjects.Object.tag, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem strkey_to_address_wire (table : Table) (memory : Option MemoryState) (index : Nat)
    (bytes : ByteArray) (tag : Value.Tag) (address : StrKey.Address)
    (capacity : table.size < 2^31) (fits : index < 2^31)
    (found : (tag = 72 ∧ table[index]? = some (.bytes bytes)) ∨
      (tag = 73 ∧ table[index]? = some (.string bytes)))
    (parsed : StrKey.decode bytes = some address) :
    invoke ⟨"a", "1", 0⟩ #[.i64 (GuestObjects.reference index tag)] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 77)))
        memory
        state := table.push (addressObject address) } := by
  simp [invoke, operation, execute, read_input_reference table index bytes fits tag found, parsed,
    GuestObjects.alloc, capacity, Bind.bind, Except.bind]

theorem address_to_strkey_wire (table : Table) (memory : Option MemoryState) (index : Nat)
    (address : StrKey.Address) (capacity : table.size < 2^31) (fits : index < 2^31)
    (found : table[index]? = some (addressObject address)) :
    invoke ⟨"a", "2", 0⟩ #[.i64 (GuestObjects.reference index 77)] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 73)))
        memory
        state := table.push (.string (StrKey.encode address)) } := by
  have lookup : GuestObjects.lookup table (GuestObjects.reference index 77#8) =
      .ok (addressObject address) := by
    rw [GuestObjects.lookup_reference _ _ _ fits, found]
    simp
  cases address <;>
    simp [invoke, operation, execute, readAddress, GuestObjects.alloc, capacity,
      GuestObjects.Object.tag, lookup, addressObject, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem invalid_strkey_keeps_state (table : Table) (memory : Option MemoryState) (index : Nat)
    (bytes : ByteArray) (tag : Value.Tag) (fits : index < 2^31)
    (found : (tag = 72 ∧ table[index]? = some (.bytes bytes)) ∨
      (tag = 73 ∧ table[index]? = some (.string bytes)))
    (failed : StrKey.decode bytes = none) :
    invoke ⟨"a", "1", 0⟩ #[.i64 (GuestObjects.reference index tag)] memory table =
      { result := .error GuestObjects.invalidValue, memory, state := table } := by
  simp [invoke, operation, execute, read_input_reference table index bytes fits tag found, failed,
    Bind.bind, Except.bind]
  rfl

end SorobanLean.Host.GuestStrKey
