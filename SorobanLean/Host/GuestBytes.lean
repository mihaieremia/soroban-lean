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

/-!
Import-pinned `b/*` replies on the decoded byte string. Metering stays outside.
-/

private theorem invoke_ok (imported : Import) (op : Operation)
    (table : Table) (memory : Option MemoryState) (args : Array Wasm.Value)
    (wire : Word) (next : Table) (updated : Option MemoryState)
    (dispatch : operation imported = some op)
    (step : execute table memory op args.toList = .ok (wire, next, updated)) :
    invoke imported args memory table =
      { result := .ok (some (.i64 wire)), memory := updated, state := next } := by
  simp [invoke, reply, dispatch, step]

private theorem invoke_trap (imported : Import) (op : Operation)
    (table : Table) (memory : Option MemoryState) (args : Array Wasm.Value) (trap : Trap)
    (dispatch : operation imported = some op)
    (step : execute table memory op args.toList = .error trap) :
    invoke imported args memory table =
      { result := .error trap, memory, state := table } := by
  simp [invoke, reply, dispatch, step]

private theorem bytes_ok (table : Table) (memory : Option MemoryState) (bytes : ByteArray)
    (capacity : table.size < 2^31) :
    returnBytes table memory (.ok bytes) =
      .ok (GuestObjects.reference table.size 72, table.push (.bytes bytes), memory) := by
  simp [returnBytes, allocate, GuestObjects.alloc, Object.tag, capacity, Except.mapError,
    Except.map, Bind.bind, Except.bind]

private theorem bytes_error (table : Table) (memory : Option MemoryState) (err : Bytes.Error) :
    returnBytes table memory (.error err) = .error (errorTrap err) := by
  simp [returnBytes, errorTrap, Except.mapError, Bind.bind, Except.bind]

private theorem number_ok (table : Table) (memory : Option MemoryState) (value : Nat) :
    returnNumber table memory (.ok value) =
      .ok (Value.fromU32 (BitVec.ofNat 32 value), table, memory) := by
  simp [returnNumber, Except.mapError, Except.map]

private theorem number_error (table : Table) (memory : Option MemoryState) (err : Bytes.Error) :
    returnNumber table memory (.error err) = .error (errorTrap err) := by
  simp [returnNumber, errorTrap, Except.mapError, Except.map]

private theorem object_ok (table : Table) (memory : Option MemoryState)
    (object : Object) (tag : Value.Tag) (capacity : table.size < 2^31)
    (tagged : object.tag = tag) :
    allocate table memory object =
      .ok (GuestObjects.reference table.size tag, table.push object, memory) := by
  simp [allocate, GuestObjects.alloc, tagged, capacity, Except.map]

theorem copy_to_error (table : Table) (memory : Option MemoryState) (wire : Word)
    (bufferPos memoryPos count : BitVec 32) (bytes : ByteArray) (trap : Trap)
    (input : readBytes table wire = .ok bytes)
    (copy : BytesMemory.copyToLinearMemory memory bytes bufferPos.toNat memoryPos.toNat
      count.toNat = .error trap) :
    invoke ⟨"b", "1", 0⟩ #[.i64 wire, .i64 (Value.fromU32 bufferPos),
      .i64 (Value.fromU32 memoryPos), .i64 (Value.fromU32 count)] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"b", "1", 0⟩ .copyTo table memory _ trap rfl ?_
  simp [execute, input, copy, Bind.bind, Except.bind]

theorem copy_to_bad_handle (table : Table) (memory : Option MemoryState) (wire : Word)
    (bufferPos memoryPos count : BitVec 32) (trap : Trap)
    (input : readBytes table wire = .error trap) :
    invoke ⟨"b", "1", 0⟩ #[.i64 wire, .i64 (Value.fromU32 bufferPos),
      .i64 (Value.fromU32 memoryPos), .i64 (Value.fromU32 count)] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"b", "1", 0⟩ .copyTo table memory _ trap rfl ?_
  simp [execute, input, Bind.bind, Except.bind]

theorem copy_from_vm (table : Table) (memory : Option MemoryState) (wire : Word)
    (bufferPos memoryPos count : BitVec 32) (bytes updated : ByteArray)
    (input : readBytes table wire = .ok bytes)
    (copy : BytesMemory.copyFromLinearMemory memory bytes bufferPos.toNat memoryPos.toNat
      count.toNat = .ok updated)
    (capacity : table.size < 2^31) :
    invoke ⟨"b", "2", 0⟩ #[.i64 wire, .i64 (Value.fromU32 bufferPos),
      .i64 (Value.fromU32 memoryPos), .i64 (Value.fromU32 count)] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 72)))
        memory
        state := table.push (.bytes updated) } := by
  refine invoke_ok ⟨"b", "2", 0⟩ .copyFrom table memory _ _ _ _ rfl ?_
  simp [execute, input, copy, object_ok table memory (.bytes updated) 72 capacity rfl,
    Bind.bind, Except.bind]

theorem copy_from_error (table : Table) (memory : Option MemoryState) (wire : Word)
    (bufferPos memoryPos count : BitVec 32) (bytes : ByteArray) (trap : Trap)
    (input : readBytes table wire = .ok bytes)
    (copy : BytesMemory.copyFromLinearMemory memory bytes bufferPos.toNat memoryPos.toNat
      count.toNat = .error trap) :
    invoke ⟨"b", "2", 0⟩ #[.i64 wire, .i64 (Value.fromU32 bufferPos),
      .i64 (Value.fromU32 memoryPos), .i64 (Value.fromU32 count)] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"b", "2", 0⟩ .copyFrom table memory _ trap rfl ?_
  simp [execute, input, copy, Bind.bind, Except.bind]

theorem new_from_vm (table : Table) (memory : Option MemoryState)
    (memoryPos count : BitVec 32) (bytes : ByteArray)
    (copied : BytesMemory.newFromLinearMemory memory memoryPos.toNat count.toNat = .ok bytes)
    (capacity : table.size < 2^31) :
    invoke ⟨"b", "3", 0⟩ #[.i64 (Value.fromU32 memoryPos), .i64 (Value.fromU32 count)] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 72)))
        memory
        state := table.push (.bytes bytes) } := by
  refine invoke_ok ⟨"b", "3", 0⟩ .newFrom table memory _ _ _ _ rfl ?_
  simp [execute, copied, object_ok table memory (.bytes bytes) 72 capacity rfl, Bind.bind, Except.bind]

theorem new_from_error (table : Table) (memory : Option MemoryState)
    (memoryPos count : BitVec 32) (trap : Trap)
    (copied : BytesMemory.newFromLinearMemory memory memoryPos.toNat count.toNat = .error trap) :
    invoke ⟨"b", "3", 0⟩ #[.i64 (Value.fromU32 memoryPos), .i64 (Value.fromU32 count)] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"b", "3", 0⟩ .newFrom table memory _ trap rfl ?_
  simp [execute, copied, Bind.bind, Except.bind]

theorem new_vm (table : Table) (memory : Option MemoryState) (capacity : table.size < 2^31) :
    invoke ⟨"b", "4", 0⟩ #[] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 72)))
        memory
        state := table.push (.bytes Bytes.new) } := by
  refine invoke_ok ⟨"b", "4", 0⟩ .new table memory _ _ _ _ rfl ?_
  simp [execute, object_ok table memory (.bytes Bytes.new) 72 capacity rfl]

theorem put_vm (table : Table) (memory : Option MemoryState)
    (wire : Word) (index byte : BitVec 32) (bytes updated : ByteArray)
    (input : readBytes table wire = .ok bytes)
    (model : Bytes.put bytes index.toNat byte.toNat = .ok updated)
    (capacity : table.size < 2^31) :
    invoke ⟨"b", "5", 0⟩ #[.i64 wire, .i64 (Value.fromU32 index), .i64 (Value.fromU32 byte)]
        memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 72)))
        memory
        state := table.push (.bytes updated) } := by
  refine invoke_ok ⟨"b", "5", 0⟩ .put table memory _ _ _ _ rfl ?_
  simp [execute, input, model, bytes_ok table memory updated capacity, Bind.bind, Except.bind]

theorem put_bad_handle (table : Table) (memory : Option MemoryState)
    (wire : Word) (index byte : BitVec 32) (trap : Trap)
    (input : readBytes table wire = .error trap) :
    invoke ⟨"b", "5", 0⟩ #[.i64 wire, .i64 (Value.fromU32 index), .i64 (Value.fromU32 byte)]
        memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"b", "5", 0⟩ .put table memory _ trap rfl ?_
  simp [execute, input, Bind.bind, Except.bind]

theorem put_rejected (table : Table) (memory : Option MemoryState)
    (wire : Word) (index byte : BitVec 32) (bytes : ByteArray) (err : Bytes.Error)
    (input : readBytes table wire = .ok bytes)
    (model : Bytes.put bytes index.toNat byte.toNat = .error err) :
    invoke ⟨"b", "5", 0⟩ #[.i64 wire, .i64 (Value.fromU32 index), .i64 (Value.fromU32 byte)]
        memory table =
      { result := .error (errorTrap err), memory, state := table } := by
  refine invoke_trap ⟨"b", "5", 0⟩ .put table memory _ _ rfl ?_
  simp [execute, input, model, bytes_error, Bind.bind, Except.bind]

theorem get_vm (table : Table) (memory : Option MemoryState)
    (wire : Word) (index : BitVec 32) (bytes : ByteArray) (value : Nat)
    (input : readBytes table wire = .ok bytes)
    (model : Bytes.get bytes index.toNat = .ok value) :
    invoke ⟨"b", "6", 0⟩ #[.i64 wire, .i64 (Value.fromU32 index)] memory table =
      { result := .ok (some (.i64 (Value.fromU32 (BitVec.ofNat 32 value))))
        memory, state := table } := by
  refine invoke_ok ⟨"b", "6", 0⟩ .get table memory _ _ _ _ rfl ?_
  simp [execute, input, model, number_ok, Bind.bind, Except.bind]

theorem get_bad_handle (table : Table) (memory : Option MemoryState)
    (wire : Word) (index : BitVec 32) (trap : Trap) (input : readBytes table wire = .error trap) :
    invoke ⟨"b", "6", 0⟩ #[.i64 wire, .i64 (Value.fromU32 index)] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"b", "6", 0⟩ .get table memory _ trap rfl ?_
  simp [execute, input, Bind.bind, Except.bind]

theorem get_rejected (table : Table) (memory : Option MemoryState)
    (wire : Word) (index : BitVec 32) (bytes : ByteArray) (err : Bytes.Error)
    (input : readBytes table wire = .ok bytes)
    (model : Bytes.get bytes index.toNat = .error err) :
    invoke ⟨"b", "6", 0⟩ #[.i64 wire, .i64 (Value.fromU32 index)] memory table =
      { result := .error (errorTrap err), memory, state := table } := by
  refine invoke_trap ⟨"b", "6", 0⟩ .get table memory _ _ rfl ?_
  simp [execute, input, model, number_error, Bind.bind, Except.bind]

theorem del_vm (table : Table) (memory : Option MemoryState)
    (wire : Word) (index : BitVec 32) (bytes updated : ByteArray)
    (input : readBytes table wire = .ok bytes)
    (model : Bytes.del bytes index.toNat = .ok updated) (capacity : table.size < 2^31) :
    invoke ⟨"b", "7", 0⟩ #[.i64 wire, .i64 (Value.fromU32 index)] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 72)))
        memory
        state := table.push (.bytes updated) } := by
  refine invoke_ok ⟨"b", "7", 0⟩ .del table memory _ _ _ _ rfl ?_
  simp [execute, input, model, bytes_ok table memory updated capacity, Bind.bind, Except.bind]

theorem del_bad_handle (table : Table) (memory : Option MemoryState)
    (wire : Word) (index : BitVec 32) (trap : Trap) (input : readBytes table wire = .error trap) :
    invoke ⟨"b", "7", 0⟩ #[.i64 wire, .i64 (Value.fromU32 index)] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"b", "7", 0⟩ .del table memory _ trap rfl ?_
  simp [execute, input, Bind.bind, Except.bind]

theorem del_rejected (table : Table) (memory : Option MemoryState)
    (wire : Word) (index : BitVec 32) (bytes : ByteArray) (err : Bytes.Error)
    (input : readBytes table wire = .ok bytes)
    (model : Bytes.del bytes index.toNat = .error err) :
    invoke ⟨"b", "7", 0⟩ #[.i64 wire, .i64 (Value.fromU32 index)] memory table =
      { result := .error (errorTrap err), memory, state := table } := by
  refine invoke_trap ⟨"b", "7", 0⟩ .del table memory _ _ rfl ?_
  simp [execute, input, model, bytes_error, Bind.bind, Except.bind]

theorem len_vm (table : Table) (memory : Option MemoryState)
    (wire : Word) (bytes : ByteArray) (count : Nat)
    (input : readBytes table wire = .ok bytes) (model : Bytes.len bytes = .ok count) :
    invoke ⟨"b", "8", 0⟩ #[.i64 wire] memory table =
      { result := .ok (some (.i64 (Value.fromU32 (BitVec.ofNat 32 count))))
        memory, state := table } := by
  refine invoke_ok ⟨"b", "8", 0⟩ .len table memory _ _ _ _ rfl ?_
  simp [execute, input, model, number_ok, Bind.bind, Except.bind]

theorem len_bad_handle (table : Table) (memory : Option MemoryState)
    (wire : Word) (trap : Trap) (input : readBytes table wire = .error trap) :
    invoke ⟨"b", "8", 0⟩ #[.i64 wire] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"b", "8", 0⟩ .len table memory _ trap rfl ?_
  simp [execute, input, Bind.bind, Except.bind]

theorem len_rejected (table : Table) (memory : Option MemoryState)
    (wire : Word) (bytes : ByteArray) (err : Bytes.Error)
    (input : readBytes table wire = .ok bytes) (model : Bytes.len bytes = .error err) :
    invoke ⟨"b", "8", 0⟩ #[.i64 wire] memory table =
      { result := .error (errorTrap err), memory, state := table } := by
  refine invoke_trap ⟨"b", "8", 0⟩ .len table memory _ _ rfl ?_
  simp [execute, input, model, number_error, Bind.bind, Except.bind]

theorem push_vm (table : Table) (memory : Option MemoryState)
    (wire : Word) (byte : BitVec 32) (bytes updated : ByteArray)
    (input : readBytes table wire = .ok bytes)
    (model : Bytes.push bytes byte.toNat = .ok updated) (capacity : table.size < 2^31) :
    invoke ⟨"b", "9", 0⟩ #[.i64 wire, .i64 (Value.fromU32 byte)] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 72)))
        memory
        state := table.push (.bytes updated) } := by
  refine invoke_ok ⟨"b", "9", 0⟩ .push table memory _ _ _ _ rfl ?_
  simp [execute, input, model, bytes_ok table memory updated capacity, Bind.bind, Except.bind]

theorem push_bad_handle (table : Table) (memory : Option MemoryState)
    (wire : Word) (byte : BitVec 32) (trap : Trap) (input : readBytes table wire = .error trap) :
    invoke ⟨"b", "9", 0⟩ #[.i64 wire, .i64 (Value.fromU32 byte)] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"b", "9", 0⟩ .push table memory _ trap rfl ?_
  simp [execute, input, Bind.bind, Except.bind]

theorem push_rejected (table : Table) (memory : Option MemoryState)
    (wire : Word) (byte : BitVec 32) (bytes : ByteArray) (err : Bytes.Error)
    (input : readBytes table wire = .ok bytes)
    (model : Bytes.push bytes byte.toNat = .error err) :
    invoke ⟨"b", "9", 0⟩ #[.i64 wire, .i64 (Value.fromU32 byte)] memory table =
      { result := .error (errorTrap err), memory, state := table } := by
  refine invoke_trap ⟨"b", "9", 0⟩ .push table memory _ _ rfl ?_
  simp [execute, input, model, bytes_error, Bind.bind, Except.bind]

theorem pop_vm (table : Table) (memory : Option MemoryState)
    (wire : Word) (bytes updated : ByteArray) (input : readBytes table wire = .ok bytes)
    (model : Bytes.pop bytes = .ok updated) (capacity : table.size < 2^31) :
    invoke ⟨"b", "a", 0⟩ #[.i64 wire] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 72)))
        memory
        state := table.push (.bytes updated) } := by
  refine invoke_ok ⟨"b", "a", 0⟩ .pop table memory _ _ _ _ rfl ?_
  simp [execute, input, model, bytes_ok table memory updated capacity, Bind.bind, Except.bind]

theorem pop_bad_handle (table : Table) (memory : Option MemoryState)
    (wire : Word) (trap : Trap) (input : readBytes table wire = .error trap) :
    invoke ⟨"b", "a", 0⟩ #[.i64 wire] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"b", "a", 0⟩ .pop table memory _ trap rfl ?_
  simp [execute, input, Bind.bind, Except.bind]

theorem pop_rejected (table : Table) (memory : Option MemoryState)
    (wire : Word) (bytes : ByteArray) (err : Bytes.Error)
    (input : readBytes table wire = .ok bytes) (model : Bytes.pop bytes = .error err) :
    invoke ⟨"b", "a", 0⟩ #[.i64 wire] memory table =
      { result := .error (errorTrap err), memory, state := table } := by
  refine invoke_trap ⟨"b", "a", 0⟩ .pop table memory _ _ rfl ?_
  simp [execute, input, model, bytes_error, Bind.bind, Except.bind]

theorem front_vm (table : Table) (memory : Option MemoryState)
    (wire : Word) (bytes : ByteArray) (value : Nat)
    (input : readBytes table wire = .ok bytes) (model : Bytes.front bytes = .ok value) :
    invoke ⟨"b", "b", 0⟩ #[.i64 wire] memory table =
      { result := .ok (some (.i64 (Value.fromU32 (BitVec.ofNat 32 value))))
        memory, state := table } := by
  refine invoke_ok ⟨"b", "b", 0⟩ .front table memory _ _ _ _ rfl ?_
  simp [execute, input, model, number_ok, Bind.bind, Except.bind]

theorem front_bad_handle (table : Table) (memory : Option MemoryState)
    (wire : Word) (trap : Trap) (input : readBytes table wire = .error trap) :
    invoke ⟨"b", "b", 0⟩ #[.i64 wire] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"b", "b", 0⟩ .front table memory _ trap rfl ?_
  simp [execute, input, Bind.bind, Except.bind]

theorem front_rejected (table : Table) (memory : Option MemoryState)
    (wire : Word) (bytes : ByteArray) (err : Bytes.Error)
    (input : readBytes table wire = .ok bytes) (model : Bytes.front bytes = .error err) :
    invoke ⟨"b", "b", 0⟩ #[.i64 wire] memory table =
      { result := .error (errorTrap err), memory, state := table } := by
  refine invoke_trap ⟨"b", "b", 0⟩ .front table memory _ _ rfl ?_
  simp [execute, input, model, number_error, Bind.bind, Except.bind]

theorem back_vm (table : Table) (memory : Option MemoryState)
    (wire : Word) (bytes : ByteArray) (value : Nat)
    (input : readBytes table wire = .ok bytes) (model : Bytes.back bytes = .ok value) :
    invoke ⟨"b", "c", 0⟩ #[.i64 wire] memory table =
      { result := .ok (some (.i64 (Value.fromU32 (BitVec.ofNat 32 value))))
        memory, state := table } := by
  refine invoke_ok ⟨"b", "c", 0⟩ .back table memory _ _ _ _ rfl ?_
  simp [execute, input, model, number_ok, Bind.bind, Except.bind]

theorem back_bad_handle (table : Table) (memory : Option MemoryState)
    (wire : Word) (trap : Trap) (input : readBytes table wire = .error trap) :
    invoke ⟨"b", "c", 0⟩ #[.i64 wire] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"b", "c", 0⟩ .back table memory _ trap rfl ?_
  simp [execute, input, Bind.bind, Except.bind]

theorem back_rejected (table : Table) (memory : Option MemoryState)
    (wire : Word) (bytes : ByteArray) (err : Bytes.Error)
    (input : readBytes table wire = .ok bytes) (model : Bytes.back bytes = .error err) :
    invoke ⟨"b", "c", 0⟩ #[.i64 wire] memory table =
      { result := .error (errorTrap err), memory, state := table } := by
  refine invoke_trap ⟨"b", "c", 0⟩ .back table memory _ _ rfl ?_
  simp [execute, input, model, number_error, Bind.bind, Except.bind]

theorem insert_vm (table : Table) (memory : Option MemoryState)
    (wire : Word) (index byte : BitVec 32) (bytes updated : ByteArray)
    (input : readBytes table wire = .ok bytes)
    (model : Bytes.insert bytes index.toNat byte.toNat = .ok updated)
    (capacity : table.size < 2^31) :
    invoke ⟨"b", "d", 0⟩ #[.i64 wire, .i64 (Value.fromU32 index), .i64 (Value.fromU32 byte)]
        memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 72)))
        memory
        state := table.push (.bytes updated) } := by
  refine invoke_ok ⟨"b", "d", 0⟩ .insert table memory _ _ _ _ rfl ?_
  simp [execute, input, model, bytes_ok table memory updated capacity, Bind.bind, Except.bind]

theorem insert_bad_handle (table : Table) (memory : Option MemoryState)
    (wire : Word) (index byte : BitVec 32) (trap : Trap)
    (input : readBytes table wire = .error trap) :
    invoke ⟨"b", "d", 0⟩ #[.i64 wire, .i64 (Value.fromU32 index), .i64 (Value.fromU32 byte)]
        memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"b", "d", 0⟩ .insert table memory _ trap rfl ?_
  simp [execute, input, Bind.bind, Except.bind]

theorem insert_rejected (table : Table) (memory : Option MemoryState)
    (wire : Word) (index byte : BitVec 32) (bytes : ByteArray) (err : Bytes.Error)
    (input : readBytes table wire = .ok bytes)
    (model : Bytes.insert bytes index.toNat byte.toNat = .error err) :
    invoke ⟨"b", "d", 0⟩ #[.i64 wire, .i64 (Value.fromU32 index), .i64 (Value.fromU32 byte)]
        memory table =
      { result := .error (errorTrap err), memory, state := table } := by
  refine invoke_trap ⟨"b", "d", 0⟩ .insert table memory _ _ rfl ?_
  simp [execute, input, model, bytes_error, Bind.bind, Except.bind]

theorem append_vm (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (left right updated : ByteArray)
    (decodedLeft : readBytes table lhs = .ok left) (decodedRight : readBytes table rhs = .ok right)
    (model : Bytes.append left right = .ok updated) (capacity : table.size < 2^31) :
    invoke ⟨"b", "e", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 72)))
        memory
        state := table.push (.bytes updated) } := by
  refine invoke_ok ⟨"b", "e", 0⟩ .append table memory _ _ _ _ rfl ?_
  simp [execute, decodedLeft, decodedRight, model, bytes_ok table memory updated capacity,
    Bind.bind, Except.bind]

theorem append_bad_handle (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (trap : Trap) (decoded : readBytes table lhs = .error trap) :
    invoke ⟨"b", "e", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"b", "e", 0⟩ .append table memory _ trap rfl ?_
  simp [execute, decoded, Bind.bind, Except.bind]

theorem append_rejected (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (left right : ByteArray) (err : Bytes.Error)
    (decodedLeft : readBytes table lhs = .ok left) (decodedRight : readBytes table rhs = .ok right)
    (model : Bytes.append left right = .error err) :
    invoke ⟨"b", "e", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      { result := .error (errorTrap err), memory, state := table } := by
  refine invoke_trap ⟨"b", "e", 0⟩ .append table memory _ _ rfl ?_
  simp [execute, decodedLeft, decodedRight, model, bytes_error, Bind.bind, Except.bind]

theorem slice_vm (table : Table) (memory : Option MemoryState)
    (wire : Word) (start stop : BitVec 32) (bytes updated : ByteArray)
    (input : readBytes table wire = .ok bytes)
    (model : Bytes.slice bytes start.toNat stop.toNat = .ok updated)
    (capacity : table.size < 2^31) :
    invoke ⟨"b", "f", 0⟩ #[.i64 wire, .i64 (Value.fromU32 start), .i64 (Value.fromU32 stop)]
        memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 72)))
        memory
        state := table.push (.bytes updated) } := by
  refine invoke_ok ⟨"b", "f", 0⟩ .slice table memory _ _ _ _ rfl ?_
  simp [execute, input, model, bytes_ok table memory updated capacity, Bind.bind, Except.bind]

theorem slice_bad_handle (table : Table) (memory : Option MemoryState)
    (wire : Word) (start stop : BitVec 32) (trap : Trap)
    (input : readBytes table wire = .error trap) :
    invoke ⟨"b", "f", 0⟩ #[.i64 wire, .i64 (Value.fromU32 start), .i64 (Value.fromU32 stop)]
        memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"b", "f", 0⟩ .slice table memory _ trap rfl ?_
  simp [execute, input, Bind.bind, Except.bind]

theorem slice_rejected (table : Table) (memory : Option MemoryState)
    (wire : Word) (start stop : BitVec 32) (bytes : ByteArray) (err : Bytes.Error)
    (input : readBytes table wire = .ok bytes)
    (model : Bytes.slice bytes start.toNat stop.toNat = .error err) :
    invoke ⟨"b", "f", 0⟩ #[.i64 wire, .i64 (Value.fromU32 start), .i64 (Value.fromU32 stop)]
        memory table =
      { result := .error (errorTrap err), memory, state := table } := by
  refine invoke_trap ⟨"b", "f", 0⟩ .slice table memory _ _ rfl ?_
  simp [execute, input, model, bytes_error, Bind.bind, Except.bind]

theorem string_copy_error (table : Table) (memory : Option MemoryState) (wire : Word)
    (bufferPos memoryPos count : BitVec 32) (bytes : ByteArray) (trap : Trap)
    (input : readString table wire = .ok bytes)
    (copy : BytesMemory.copyToLinearMemory memory bytes bufferPos.toNat memoryPos.toNat
      count.toNat = .error trap) :
    invoke ⟨"b", "g", 0⟩ #[.i64 wire, .i64 (Value.fromU32 bufferPos),
      .i64 (Value.fromU32 memoryPos), .i64 (Value.fromU32 count)] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"b", "g", 0⟩ .stringCopyTo table memory _ trap rfl ?_
  simp [execute, input, copy, readStringArgument, Except.mapError, Bind.bind, Except.bind]

theorem string_copy_bad_handle (table : Table) (memory : Option MemoryState) (wire : Word)
    (bufferPos memoryPos count : BitVec 32) (trap : Trap)
    (input : readString table wire = .error trap) :
    invoke ⟨"b", "g", 0⟩ #[.i64 wire, .i64 (Value.fromU32 bufferPos),
      .i64 (Value.fromU32 memoryPos), .i64 (Value.fromU32 count)] memory table =
      { result := .error GuestObjects.invalidValue, memory, state := table } := by
  refine invoke_trap ⟨"b", "g", 0⟩ .stringCopyTo table memory _ _ rfl ?_
  simp [execute, input, readStringArgument, Except.mapError, Bind.bind, Except.bind]

theorem string_new_error (table : Table) (memory : Option MemoryState)
    (memoryPos count : BitVec 32) (trap : Trap)
    (copied : BytesMemory.newFromLinearMemory memory memoryPos.toNat count.toNat = .error trap) :
    invoke ⟨"b", "i", 0⟩ #[.i64 (Value.fromU32 memoryPos), .i64 (Value.fromU32 count)] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"b", "i", 0⟩ .stringNewFrom table memory _ trap rfl ?_
  simp [execute, copied, Bind.bind, Except.bind]

theorem string_len_bad_handle (table : Table) (memory : Option MemoryState)
    (wire : Word) (trap : Trap) (input : readString table wire = .error trap) :
    invoke ⟨"b", "k", 0⟩ #[.i64 wire] memory table =
      { result := .error GuestObjects.invalidValue, memory, state := table } := by
  refine invoke_trap ⟨"b", "k", 0⟩ .stringLen table memory _ _ rfl ?_
  simp [execute, input, readStringArgument, Except.mapError, Bind.bind, Except.bind]

theorem string_len_rejected (table : Table) (memory : Option MemoryState)
    (wire : Word) (bytes : ByteArray) (err : Bytes.Error)
    (input : readString table wire = .ok bytes) (model : Bytes.len bytes = .error err) :
    invoke ⟨"b", "k", 0⟩ #[.i64 wire] memory table =
      { result := .error (errorTrap err), memory, state := table } := by
  refine invoke_trap ⟨"b", "k", 0⟩ .stringLen table memory _ _ rfl ?_
  simp [execute, input, model, readStringArgument, number_error, Except.mapError,
    Bind.bind, Except.bind]

theorem string_as_bytes_vm (table : Table) (memory : Option MemoryState)
    (wire : Word) (bytes : ByteArray) (input : readString table wire = .ok bytes)
    (capacity : table.size < 2^31) :
    invoke ⟨"b", "n", 0⟩ #[.i64 wire] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 72)))
        memory
        state := table.push (.bytes bytes) } := by
  refine invoke_ok ⟨"b", "n", 0⟩ .stringToBytes table memory _ _ _ _ rfl ?_
  simp [execute, input, object_ok table memory (.bytes bytes) 72 capacity rfl, Bind.bind, Except.bind]

theorem string_as_bytes_error (table : Table) (memory : Option MemoryState)
    (wire : Word) (trap : Trap) (input : readString table wire = .error trap) :
    invoke ⟨"b", "n", 0⟩ #[.i64 wire] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"b", "n", 0⟩ .stringToBytes table memory _ trap rfl ?_
  simp [execute, input, Bind.bind, Except.bind]

theorem bytes_as_string_vm (table : Table) (memory : Option MemoryState)
    (wire : Word) (bytes : ByteArray) (input : readBytes table wire = .ok bytes)
    (capacity : table.size < 2^31) :
    invoke ⟨"b", "o", 0⟩ #[.i64 wire] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 73)))
        memory
        state := table.push (.string bytes) } := by
  refine invoke_ok ⟨"b", "o", 0⟩ .bytesToString table memory _ _ _ _ rfl ?_
  simp [execute, input, object_ok table memory (.string bytes) 73 capacity rfl, Bind.bind, Except.bind]

theorem bytes_as_string_error (table : Table) (memory : Option MemoryState)
    (wire : Word) (trap : Trap) (input : readBytes table wire = .error trap) :
    invoke ⟨"b", "o", 0⟩ #[.i64 wire] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"b", "o", 0⟩ .bytesToString table memory _ trap rfl ?_
  simp [execute, input, Bind.bind, Except.bind]

end SorobanLean.Host.GuestBytes
