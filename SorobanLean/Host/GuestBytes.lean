import SorobanLean.Host.Bytes
import SorobanLean.Host.BytesMemory
import SorobanLean.Host.GuestObjects

namespace SorobanLean.Host.GuestBytes

open SorobanLean.Wasm
open GuestObjects (Object Table Word readBytes readString)

private inductive Operation where
  | copyTo | copyFrom | newFrom
  | new | put | get | del | len | push | pop | front | back | insert | append | slice
  | stringToBytes | bytesToString
  | stringCopyTo | stringNewFrom | stringLen

private def operation (imported : Import) : Option Operation :=
  if imported.moduleName != "b" then none else
    match imported.fieldName with
    | "1" => some .copyTo
    | "2" => some .copyFrom
    | "3" => some .newFrom
    | "4" => some .new
    | "5" => some .put
    | "6" => some .get
    | "7" => some .del
    | "8" => some .len
    | "9" => some .push
    | "a" => some .pop
    | "b" => some .front
    | "c" => some .back
    | "d" => some .insert
    | "e" => some .append
    | "f" => some .slice
    | "g" => some .stringCopyTo
    | "i" => some .stringNewFrom
    | "k" => some .stringLen
    | "n" => some .stringToBytes
    | "o" => some .bytesToString
    | _ => none

private def Operation.arity : Operation → Nat
  | .copyTo | .copyFrom | .stringCopyTo => 4
  | .put | .insert | .slice => 3
  | .newFrom | .stringNewFrom | .get | .del | .push | .append => 2
  | .new => 0
  | _ => 1

def supports (imported : Import) : Bool := (operation imported).isSome

def linkImport (wasm : Module) (imported : Import) : Except Trap Unit := do
  let some op := operation imported | throw .unsupportedImport
  let some signature := wasm.types[imported.typeIndex]? | throw .badIndex
  if signature.params != Array.replicate op.arity .i64 || signature.result != some .i64 then
    throw .typeMismatch

/-- Only the Wasm export named `memory` is accessible to Soroban host functions. -/
def withVisibleMemory (wasm : Module) (host : VM.Host σ) : VM.Host σ :=
  if wasm.exports.any (fun entry => entry.name == "memory" && entry.kind == .memory &&
      entry.index == 0) then host
  else fun imported args memory state =>
    { host imported args none state with memory }

theorem private_memory_is_hidden (wasm : Module) (host : VM.Host σ) (imported : Import)
    (args : Array Wasm.Value) (memory : Option MemoryState) (state : σ)
    (hidden : wasm.exports.any (fun entry => entry.name == "memory" && entry.kind == .memory &&
      entry.index == 0) = false) :
    withVisibleMemory wasm host imported args memory state =
      { host imported args none state with memory } := by
  simp [withVisibleMemory, hidden]

def errorTrap : Bytes.Error → Trap
  | .indexBounds => .hostError 4 1
  | .invalidInput => .hostError 4 2
  | .arithDomain => .hostError 8 0

private def readNat (wire : Word) : Except Trap Nat :=
  (GuestObjects.readU32 wire).map BitVec.toNat

@[simp] private theorem readNat_fromU32 (bits : BitVec 32) :
    readNat (Value.fromU32 bits) = .ok bits.toNat := by
  simp [readNat, GuestObjects.readU32, Value.fromU32, Value.tryU32, Pure.pure, Except.pure, Except.map]

private def readStringArgument (table : Table) (wire : Word) : Except Trap ByteArray :=
  (readString table wire).mapError fun _ => GuestObjects.invalidValue

private abbrev Result := Except Trap (Word × Table × Option MemoryState)

private def allocate (table : Table) (memory : Option MemoryState) (object : Object) : Result :=
  (GuestObjects.alloc table object).map fun (wire, next) => (wire, next, memory)

private def returnBytes (table : Table) (memory : Option MemoryState)
    (result : Except Bytes.Error ByteArray) : Result := do
  let bytes ← result.mapError errorTrap
  allocate table memory (.bytes bytes)

private def returnNumber (table : Table) (memory : Option MemoryState)
    (result : Except Bytes.Error Nat) : Result :=
  (result.mapError errorTrap).map fun number =>
    (Value.fromU32 (BitVec.ofNat 32 number), table, memory)

private def execute (table : Table) (memory : Option MemoryState) :
    Operation → List Wasm.Value → Result
  | .copyTo, [.i64 buffer, .i64 bufferPos, .i64 memoryPos, .i64 count] => do
    let updated ← BytesMemory.copyToLinearMemory memory
      (← readBytes table buffer) (← readNat bufferPos) (← readNat memoryPos) (← readNat count)
    return (Value.fromVoid, table, some updated)
  | .copyFrom, [.i64 buffer, .i64 bufferPos, .i64 memoryPos, .i64 count] => do
    let updated ← BytesMemory.copyFromLinearMemory memory
      (← readBytes table buffer) (← readNat bufferPos) (← readNat memoryPos) (← readNat count)
    allocate table memory (.bytes updated)
  | .newFrom, [.i64 memoryPos, .i64 count] => do
    let bytes ← BytesMemory.newFromLinearMemory memory (← readNat memoryPos) (← readNat count)
    allocate table memory (.bytes bytes)
  | .new, [] => allocate table memory (.bytes Bytes.new)
  | .put, [.i64 buffer, .i64 index, .i64 byte] => do
    returnBytes table memory (Bytes.put (← readBytes table buffer) (← readNat index) (← readNat byte))
  | .get, [.i64 buffer, .i64 index] => do
    returnNumber table memory (Bytes.get (← readBytes table buffer) (← readNat index))
  | .del, [.i64 buffer, .i64 index] => do
    returnBytes table memory (Bytes.del (← readBytes table buffer) (← readNat index))
  | .len, [.i64 buffer] => do
    returnNumber table memory (Bytes.len (← readBytes table buffer))
  | .push, [.i64 buffer, .i64 byte] => do
    returnBytes table memory (Bytes.push (← readBytes table buffer) (← readNat byte))
  | .pop, [.i64 buffer] => do
    returnBytes table memory (Bytes.pop (← readBytes table buffer))
  | .front, [.i64 buffer] => do
    returnNumber table memory (Bytes.front (← readBytes table buffer))
  | .back, [.i64 buffer] => do
    returnNumber table memory (Bytes.back (← readBytes table buffer))
  | .insert, [.i64 buffer, .i64 index, .i64 byte] => do
    returnBytes table memory (Bytes.insert (← readBytes table buffer) (← readNat index) (← readNat byte))
  | .append, [.i64 lhs, .i64 rhs] => do
    returnBytes table memory (Bytes.append (← readBytes table lhs) (← readBytes table rhs))
  | .slice, [.i64 buffer, .i64 first, .i64 last] => do
    returnBytes table memory (Bytes.slice (← readBytes table buffer) (← readNat first) (← readNat last))
  | .stringCopyTo, [.i64 buffer, .i64 bufferPos, .i64 memoryPos, .i64 count] => do
    let updated ← BytesMemory.copyToLinearMemory memory
      (← readStringArgument table buffer) (← readNat bufferPos) (← readNat memoryPos) (← readNat count)
    return (Value.fromVoid, table, some updated)
  | .stringNewFrom, [.i64 memoryPos, .i64 count] => do
    let bytes ← BytesMemory.newFromLinearMemory memory (← readNat memoryPos) (← readNat count)
    allocate table memory (.string bytes)
  | .stringLen, [.i64 buffer] => do
    returnNumber table memory (Bytes.len (← readStringArgument table buffer))
  | .stringToBytes, [.i64 string] => do
    allocate table memory (.bytes (← readString table string))
  | .bytesToString, [.i64 buffer] => do
    allocate table memory (.string (← readBytes table buffer))
  | _, _ => .error .typeMismatch

private def reply (table : Table) (memory : Option MemoryState) : Result → VM.HostReply Table
  | .error error => { result := .error error, memory, state := table }
  | .ok (wire, next, memory) => { result := .ok (some (.i64 wire)), memory, state := next }

def invoke : VM.Host Table := fun imported args memory table =>
  reply table memory <|
    match operation imported with
    | none => .error .unsupportedImport
    | some op => execute table memory op args.toList

theorem copy_to_wire (table : Table) (memory : Option MemoryState) (wire : Word)
    (bufferPos memoryPos count : BitVec 32) (bytes : ByteArray) (updated : MemoryState)
    (input : readBytes table wire = .ok bytes)
    (copy : BytesMemory.copyToLinearMemory memory bytes bufferPos.toNat memoryPos.toNat
      count.toNat = .ok updated) :
    invoke ⟨"b", "1", 0⟩ #[.i64 wire, .i64 (Value.fromU32 bufferPos),
      .i64 (Value.fromU32 memoryPos), .i64 (Value.fromU32 count)] memory table =
      { result := .ok (some (.i64 Value.fromVoid)), memory := some updated, state := table } := by
  simp [invoke, operation, execute, input, copy, reply, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem copy_from_wire (table : Table) (memory : Option MemoryState) (wire : Word)
    (bufferPos memoryPos count : BitVec 32) (bytes updated : ByteArray)
    (input : readBytes table wire = .ok bytes)
    (copy : BytesMemory.copyFromLinearMemory memory bytes bufferPos.toNat memoryPos.toNat
      count.toNat = .ok updated) :
    invoke ⟨"b", "2", 0⟩ #[.i64 wire, .i64 (Value.fromU32 bufferPos),
      .i64 (Value.fromU32 memoryPos), .i64 (Value.fromU32 count)] memory table =
      reply table memory (allocate table memory (.bytes updated)) := by
  simp [invoke, operation, execute, input, copy, Bind.bind, Except.bind]

theorem new_from_wire (table : Table) (memory : Option MemoryState)
    (memoryPos count : BitVec 32) (bytes : ByteArray)
    (copied : BytesMemory.newFromLinearMemory memory memoryPos.toNat count.toNat = .ok bytes) :
    invoke ⟨"b", "3", 0⟩ #[.i64 (Value.fromU32 memoryPos), .i64 (Value.fromU32 count)] memory table =
      reply table memory (allocate table memory (.bytes bytes)) := by
  simp [invoke, operation, execute, copied, Bind.bind, Except.bind]

theorem put_wire (table : Table) (memory : Option MemoryState)
    (wire : Word) (index byte : BitVec 32) (bytes : ByteArray)
    (input : readBytes table wire = .ok bytes) :
    invoke ⟨"b", "5", 0⟩ #[.i64 wire, .i64 (Value.fromU32 index), .i64 (Value.fromU32 byte)]
      memory table =
      reply table memory (returnBytes table memory (Bytes.put bytes index.toNat byte.toNat)) := by
  simp [invoke, operation, execute, input, Bind.bind, Except.bind]

theorem get_wire (table : Table) (memory : Option MemoryState)
    (wire : Word) (index : BitVec 32) (bytes : ByteArray)
    (input : readBytes table wire = .ok bytes) :
    invoke ⟨"b", "6", 0⟩ #[.i64 wire, .i64 (Value.fromU32 index)] memory table =
      reply table memory (returnNumber table memory (Bytes.get bytes index.toNat)) := by
  simp [invoke, operation, execute, input, Bind.bind, Except.bind]

theorem len_wire (table : Table) (memory : Option MemoryState)
    (wire : Word) (bytes : ByteArray) (input : readBytes table wire = .ok bytes) :
    invoke ⟨"b", "8", 0⟩ #[.i64 wire] memory table =
      reply table memory (returnNumber table memory (Bytes.len bytes)) := by
  simp [invoke, operation, execute, input, Bind.bind, Except.bind]

theorem bytes_as_string_wire (table : Table) (memory : Option MemoryState)
    (wire : Word) (bytes : ByteArray) (input : readBytes table wire = .ok bytes) :
    invoke ⟨"b", "o", 0⟩ #[.i64 wire] memory table =
      reply table memory (allocate table memory (.string bytes)) := by
  simp [invoke, operation, execute, input, Bind.bind, Except.bind]

theorem string_as_bytes_wire (table : Table) (memory : Option MemoryState)
    (wire : Word) (bytes : ByteArray) (input : readString table wire = .ok bytes) :
    invoke ⟨"b", "n", 0⟩ #[.i64 wire] memory table =
      reply table memory (allocate table memory (.bytes bytes)) := by
  simp [invoke, operation, execute, input, Bind.bind, Except.bind]

theorem string_copy_to_wire (table : Table) (memory : Option MemoryState) (wire : Word)
    (bufferPos memoryPos count : BitVec 32) (bytes : ByteArray) (updated : MemoryState)
    (input : readString table wire = .ok bytes)
    (copy : BytesMemory.copyToLinearMemory memory bytes bufferPos.toNat memoryPos.toNat
      count.toNat = .ok updated) :
    invoke ⟨"b", "g", 0⟩ #[.i64 wire, .i64 (Value.fromU32 bufferPos),
      .i64 (Value.fromU32 memoryPos), .i64 (Value.fromU32 count)] memory table =
      { result := .ok (some (.i64 Value.fromVoid)), memory := some updated, state := table } := by
  simp [invoke, operation, execute, input, copy, reply, readStringArgument, Except.mapError,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem string_new_from_wire (table : Table) (memory : Option MemoryState)
    (memoryPos count : BitVec 32) (bytes : ByteArray)
    (copied : BytesMemory.newFromLinearMemory memory memoryPos.toNat count.toNat = .ok bytes)
    (capacity : table.size < 2^31) :
    invoke ⟨"b", "i", 0⟩ #[.i64 (Value.fromU32 memoryPos), .i64 (Value.fromU32 count)] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 73)))
        memory
        state := table.push (.string bytes) } := by
  simp [invoke, operation, execute, copied, allocate, GuestObjects.alloc, Object.tag, capacity,
    reply, Bind.bind, Except.bind, Except.map]

theorem string_len_wire (table : Table) (memory : Option MemoryState) (wire : Word)
    (bytes : ByteArray) (input : readString table wire = .ok bytes)
    (fits : bytes.size < 2^32) :
    invoke ⟨"b", "k", 0⟩ #[.i64 wire] memory table =
      { result := .ok (some (.i64 (Value.fromU32 (BitVec.ofNat 32 bytes.size))))
        memory
        state := table } := by
  simp [invoke, operation, execute, input, readStringArgument, returnNumber, Bytes.len,
    fits, reply, Except.mapError, Bind.bind, Except.bind, Except.map]

end SorobanLean.Host.GuestBytes
