import SorobanLean.Host.GuestInt256
import SorobanLean.Host.MuxedStrKey
import SorobanLean.Wasm.SorobanMeta

namespace SorobanLean.Host.GuestStrKey

open SorobanLean.Wasm
open GuestObjects (Object Table Word)

private inductive Operation where
  | decode | encode | muxedBase | muxedId | decodeAddress | encodeAddress

private def operation (imported : Import) : Option Operation :=
  match imported.moduleName, imported.fieldName with
  | "a", "1" => some .decode
  | "a", "2" => some .encode
  | "a", "4" => some .muxedBase
  | "a", "5" => some .muxedId
  | "a", "7" => some .decodeAddress
  | "a", "8" => some .encodeAddress
  | _, _ => none

private def Operation.minProtocol : Operation → Option UInt32
  | .muxedBase | .muxedId => some 23
  | .decodeAddress | .encodeAddress => some 26
  | .decode | .encode => none

def supports (imported : Import) : Bool := (operation imported).isSome

def linkImport (wasm : Module) (imported : Import) : Except Trap Unit := do
  let some op := operation imported | throw .unsupportedImport
  if let some minimum := op.minProtocol then
    let version ← (SorobanMeta.check wasm).mapError fun error =>
      .hostError error.scError.1 error.scError.2
    if version.protocol < minimum then throw (.hostError 1 6)
  let some signature := wasm.types[imported.typeIndex]? | throw .badIndex
  unless signature.params == #[.i64] && signature.result == some .i64 do throw .typeMismatch

def addressObject : StrKey.Address → Object
  | .account key => .scalar (.address key)
  | .contract hash => .contractAddress hash

@[simp] theorem addressObject_tag (address : StrKey.Address) : (addressObject address).tag = 77 := by
  cases address <;> rfl

def muxedObject : MuxedStrKey.Address → Object
  | .account key id => .muxedAccount key id
  | .contract hash id => .muxedContract hash id

@[simp] theorem muxedObject_tag (address : MuxedStrKey.Address) : (muxedObject address).tag = 78 := by
  cases address <;> rfl

private def readObjectInput (table : Table) (wire : Word) : Except Trap Object := do
  if (Value.rawTag wire).isObject then
    GuestObjects.lookup table (GuestObjects.canonicalObjectWord wire)
  else
    let _ ← (GuestInt256.decode table wire).mapError fun _ => GuestObjects.invalidValue
    throw GuestObjects.unexpectedType

private def readInput (table : Table) (wire : Word) : Except Trap ByteArray := do
  match ← readObjectInput table wire with
  | .bytes bytes | .string bytes => return bytes
  | _ => throw GuestObjects.unexpectedType

private def readAddress (table : Table) (wire : Word) : Except Trap StrKey.Address := do
  unless Value.rawTag wire == 77 do throw GuestObjects.invalidValue
  match ← GuestObjects.lookup table (GuestObjects.canonicalObjectWord wire) with
  | .scalar (.address key) => return .account key
  | .contractAddress hash => return .contract hash
  | _ => throw GuestObjects.invalidValue

private def readMuxed (table : Table) (wire : Word) : Except Trap MuxedStrKey.Address := do
  unless Value.rawTag wire == 78 do throw GuestObjects.invalidValue
  match ← GuestObjects.lookup table (GuestObjects.canonicalObjectWord wire) with
  | .muxedAccount key id => return .account key id
  | .muxedContract hash id => return .contract hash id
  | _ => throw GuestObjects.invalidValue

private def decodeAddress (bytes : ByteArray) : Option Object :=
  if bytes.size = 56 then (StrKey.decode bytes).map addressObject
  else (MuxedStrKey.decode bytes).map muxedObject

private def encodeAddress (object : Object) : Except Trap ByteArray :=
  match object with
  | .scalar (.address key) => .ok (StrKey.encode (.account key))
  | .contractAddress hash => .ok (StrKey.encode (.contract hash))
  | .muxedAccount key id => .ok (MuxedStrKey.encode (.account key id))
  | .muxedContract hash id => .ok (MuxedStrKey.encode (.contract hash id))
  | _ => .error GuestObjects.unexpectedType

private def execute (table : Table) : Operation → List Wasm.Value → Except Trap (Word × Table)
  | .decode, [.i64 wire] => do
    let bytes ← readInput table wire
    let some address := StrKey.decode bytes | throw GuestObjects.invalidValue
    GuestObjects.alloc table (addressObject address)
  | .encode, [.i64 wire] => do
    let address ← readAddress table wire
    GuestObjects.alloc table (.string (StrKey.encode address))
  | .muxedBase, [.i64 wire] => do
    let address ← readMuxed table wire
    GuestObjects.alloc table (addressObject address.base)
  | .muxedId, [.i64 wire] => do
    let address ← readMuxed table wire
    GuestObjects.encode table (.u64 address.id)
  | .decodeAddress, [.i64 wire] => do
    let bytes ← readInput table wire
    let some address := decodeAddress bytes | throw GuestObjects.invalidValue
    GuestObjects.alloc table address
  | .encodeAddress, [.i64 wire] => do
    let object ← readObjectInput table wire
    let text ← encodeAddress object
    GuestObjects.alloc table (.string text)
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
    simp [readInput, readObjectInput, GuestObjects.lookup_reference table index _ fits, found, Value.Tag.isObject,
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

private theorem read_muxed_reference (table : Table) (index : Nat)
    (address : MuxedStrKey.Address) (fits : index < 2^31)
    (found : table[index]? = some (muxedObject address)) :
    readMuxed table (GuestObjects.reference index 78#8) = .ok address := by
  have lookup : GuestObjects.lookup table (GuestObjects.reference index 78#8) =
      .ok (muxedObject address) := by
    rw [GuestObjects.lookup_reference _ _ _ fits, found]
    simp
  cases address <;> simp [readMuxed, lookup, muxedObject, Bind.bind, Except.bind, Pure.pure,
    Except.pure]

theorem muxed_base_wire (table : Table) (memory : Option MemoryState) (index : Nat)
    (address : MuxedStrKey.Address) (capacity : table.size < 2^31) (fits : index < 2^31)
    (found : table[index]? = some (muxedObject address)) :
    invoke ⟨"a", "4", 0⟩ #[.i64 (GuestObjects.reference index 78)] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 77)))
        memory
        state := table.push (addressObject address.base) } := by
  simp [invoke, operation, execute, read_muxed_reference _ _ _ fits found, GuestObjects.alloc,
    capacity, Bind.bind, Except.bind]

theorem muxed_id_wire (table next : Table) (memory : Option MemoryState) (index : Nat)
    (address : MuxedStrKey.Address) (wire : Word) (fits : index < 2^31)
    (found : table[index]? = some (muxedObject address))
    (encoded : GuestObjects.encode table (.u64 address.id) = .ok (wire, next)) :
    invoke ⟨"a", "5", 0⟩ #[.i64 (GuestObjects.reference index 78)] memory table =
      { result := .ok (some (.i64 wire)), memory, state := next } := by
  simp [invoke, operation, execute, read_muxed_reference _ _ _ fits found, encoded, Bind.bind, Except.bind]

theorem muxed_decode_wire (table : Table) (memory : Option MemoryState) (index : Nat)
    (bytes : ByteArray) (tag : Value.Tag) (address : MuxedStrKey.Address)
    (capacity : table.size < 2^31) (fits : index < 2^31)
    (found : (tag = 72 ∧ table[index]? = some (.bytes bytes)) ∨
      (tag = 73 ∧ table[index]? = some (.string bytes)))
    (parsed : MuxedStrKey.decode bytes = some address) :
    invoke ⟨"a", "7", 0⟩ #[.i64 (GuestObjects.reference index tag)] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 78)))
        memory
        state := table.push (muxedObject address) } := by
  have canonical := (MuxedStrKey.decode_iff bytes address).mp parsed
  have size : bytes.size = 69 := by rw [← canonical, MuxedStrKey.encode_size]
  simp [invoke, operation, execute, read_input_reference _ _ _ fits _ found, decodeAddress,
    size, parsed, GuestObjects.alloc, capacity, Bind.bind, Except.bind]

theorem regular_decode_wire (table : Table) (memory : Option MemoryState) (index : Nat)
    (bytes : ByteArray) (tag : Value.Tag) (address : StrKey.Address)
    (capacity : table.size < 2^31) (fits : index < 2^31)
    (found : (tag = 72 ∧ table[index]? = some (.bytes bytes)) ∨
      (tag = 73 ∧ table[index]? = some (.string bytes)))
    (parsed : StrKey.decode bytes = some address) :
    invoke ⟨"a", "7", 0⟩ #[.i64 (GuestObjects.reference index tag)] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 77)))
        memory
        state := table.push (addressObject address) } := by
  have canonical := (StrKey.decode_iff bytes address).mp parsed
  have size : bytes.size = 56 := by rw [← canonical, StrKey.encode_size]
  simp [invoke, operation, execute, read_input_reference _ _ _ fits _ found, decodeAddress,
    size, parsed, GuestObjects.alloc, capacity, Bind.bind, Except.bind]

theorem muxed_encode_wire (table : Table) (memory : Option MemoryState) (index : Nat)
    (address : MuxedStrKey.Address) (capacity : table.size < 2^31) (fits : index < 2^31)
    (found : table[index]? = some (muxedObject address)) :
    invoke ⟨"a", "8", 0⟩ #[.i64 (GuestObjects.reference index 78)] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 73)))
        memory
        state := table.push (.string (MuxedStrKey.encode address)) } := by
  have lookup : GuestObjects.lookup table (GuestObjects.reference index 78#8) =
      .ok (muxedObject address) := by
    rw [GuestObjects.lookup_reference _ _ _ fits, found]
    simp
  cases address <;>
    simp [invoke, operation, execute, readObjectInput, lookup, Value.Tag.isObject, encodeAddress,
      muxedObject, GuestObjects.alloc, capacity, GuestObjects.Object.tag, Bind.bind, Except.bind]

theorem regular_encode_wire (table : Table) (memory : Option MemoryState) (index : Nat)
    (address : StrKey.Address) (capacity : table.size < 2^31) (fits : index < 2^31)
    (found : table[index]? = some (addressObject address)) :
    invoke ⟨"a", "8", 0⟩ #[.i64 (GuestObjects.reference index 77)] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 73)))
        memory
        state := table.push (.string (StrKey.encode address)) } := by
  have lookup : GuestObjects.lookup table (GuestObjects.reference index 77#8) =
      .ok (addressObject address) := by
    rw [GuestObjects.lookup_reference _ _ _ fits, found]
    simp
  cases address <;>
    simp [invoke, operation, execute, readObjectInput, lookup, Value.Tag.isObject, encodeAddress,
      addressObject, GuestObjects.alloc, capacity, GuestObjects.Object.tag, Bind.bind, Except.bind]

end SorobanLean.Host.GuestStrKey
