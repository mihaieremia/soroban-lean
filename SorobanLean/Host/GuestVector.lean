import SorobanLean.Host.GuestInt256
import SorobanLean.Host.GuestValueMemory
import SorobanLean.Host.ValueOrder
import SorobanLean.Host.VectorModel

namespace SorobanLean.Host.GuestVector

open SorobanLean.Wasm
open GuestObjects (Table VectorEntry Word vectorEntries)

inductive Operation where
  | new | put | get | del | len
  | pushFront | popFront | pushBack | popBack | front | back
  | insert | append | slice | firstIndex | lastIndex | binarySearch
  | newFromMemory | unpackToMemory | compare
  deriving DecidableEq

def operation (imported : Import) : Option Operation :=
  match imported.moduleName, imported.fieldName with
  | "v", "_" => some .new
  | "v", "0" => some .put
  | "v", "1" => some .get
  | "v", "2" => some .del
  | "v", "3" => some .len
  | "v", "4" => some .pushFront
  | "v", "5" => some .popFront
  | "v", "6" => some .pushBack
  | "v", "7" => some .popBack
  | "v", "8" => some .front
  | "v", "9" => some .back
  | "v", "a" => some .insert
  | "v", "b" => some .append
  | "v", "c" => some .slice
  | "v", "d" => some .firstIndex
  | "v", "e" => some .lastIndex
  | "v", "f" => some .binarySearch
  | "v", "g" => some .newFromMemory
  | "v", "h" => some .unpackToMemory
  | "x", "0" => some .compare
  | _, _ => none

def Operation.arity : Operation → Nat
  | .new => 0
  | .put | .insert | .slice | .unpackToMemory => 3
  | .len | .popFront | .popBack | .front | .back => 1
  | _ => 2

def supports (imported : Import) : Bool := (operation imported).isSome

def linkImport (wasm : Module) (imported : Import) : Except Trap Unit := do
  let some op := operation imported | throw .unsupportedImport
  let some signature := wasm.types[imported.typeIndex]? | throw .badIndex
  unless signature.params == Array.replicate op.arity .i64 && signature.result == some .i64 do
    throw .typeMismatch

def errorTrap : VectorModel.Error → Trap
  | .indexBounds => .hostError 4 1
  | .invalidInput => .hostError 4 2
  | .arithDomain => .hostError 8 0

private def readIndex (wire : Word) : Except Trap Nat :=
  ((GuestObjects.readU32 wire).map BitVec.toNat).mapError fun _ => GuestObjects.invalidValue

def readEntry (table : Table) (wire : Word) : Except Trap VectorEntry := do
  let value ← (GuestInt256.decode table wire).mapError fun _ => GuestObjects.invalidValue
  return ⟨value, some wire⟩

/-- Marshal an existing value back to the guest. Object aliases each receive a fresh
    relative reference, including objects whose payload could also fit inline. -/
def returnEntry (table : Table) (entry : VectorEntry) : Except Trap (Word × Table) :=
  match entry.source with
  | none => GuestInt256.encode table entry.value
  | some wire =>
    if (Value.rawTag wire).isObject then
      (GuestObjects.lookup table wire).bind (GuestObjects.alloc table)
    else .ok (wire, table)

def readFromMemory (table : Table) (memory : Option MemoryState) (start count : Nat) :
    Except Trap (List VectorEntry) := do
  let words ← GuestValueMemory.readWords memory start count
  words.mapM (readEntry table)

private def marshalEntries (table : Table) : List VectorEntry → Except Trap (List Word × Table)
  | [] => .ok ([], table)
  | entry :: rest => do
    let (wire, updated) ← returnEntry table entry
    let (wires, next) ← marshalEntries updated rest
    return (wire :: wires, next)

def unpackToMemory (table : Table) (memory : Option MemoryState) (entries : List VectorEntry)
    (start count : Nat) : Except Trap (MemoryState × Table) := do
  unless entries.length == count do throw (.hostError 4 9)
  let available ← GuestValueMemory.checkRange memory start count
  let (wires, next) ← marshalEntries table entries
  return (GuestValueMemory.writeWords available start wires, next)

private abbrev Result := Except Trap (Word × Table × Option MemoryState)

private def allocate (table : Table) (memory : Option MemoryState) (entries : List VectorEntry) :
    Result :=
  (GuestObjects.alloc table (.vector entries)).map fun (wire, next) => (wire, next, memory)

private def listResult (table : Table) (memory : Option MemoryState)
    (result : Except VectorModel.Error (List VectorEntry)) : Result := do
  allocate table memory (← result.mapError errorTrap)

private def entryResult (table : Table) (memory : Option MemoryState)
    (result : Except VectorModel.Error VectorEntry) : Result := do
  let (wire, next) ← returnEntry table (← result.mapError errorTrap)
  return (wire, next, memory)

private def optionIndex (index : Option Nat) : Except Trap Word :=
  match index with
  | none => .ok Value.fromVoid
  | some n =>
    if n < 2^32 then .ok (Value.fromU32 (BitVec.ofNat 32 n))
    else .error (.hostError 8 0)

private def compareEntries (lhs rhs : VectorEntry) : Except Trap Ordering :=
  .ok (ValueOrder.compareValues lhs.value rhs.value)

def orderWord : Ordering → Word
  | .lt => BitVec.ofInt 64 (-1)
  | .eq => 0
  | .gt => 1

def compareWire (table : Table) (lhs rhs : Word) : Except Trap Word := do
  let first ← readEntry table lhs
  let second ← readEntry table rhs
  unless (Value.rawTag lhs).isObject || (Value.rawTag rhs).isObject do
    throw GuestObjects.unexpectedType
  return orderWord (ValueOrder.compareValues first.value second.value)

private def execute (table : Table) (memory : Option MemoryState) :
    Operation → List Wasm.Value → Result
  | .new, [] => allocate table memory VectorModel.new
  | .put, [.i64 wire, .i64 index, .i64 value] => do
    listResult table memory
      (VectorModel.put (← vectorEntries table wire) (← readIndex index) (← readEntry table value))
  | .get, [.i64 wire, .i64 index] => do
    entryResult table memory (VectorModel.get (← vectorEntries table wire) (← readIndex index))
  | .del, [.i64 wire, .i64 index] => do
    listResult table memory (VectorModel.del (← vectorEntries table wire) (← readIndex index))
  | .len, [.i64 wire] => do
    let count ← (VectorModel.len (← vectorEntries table wire)).mapError errorTrap
    return (Value.fromU32 (BitVec.ofNat 32 count), table, memory)
  | .pushFront, [.i64 wire, .i64 value] => do
    listResult table memory (VectorModel.pushFront (← vectorEntries table wire) (← readEntry table value))
  | .popFront, [.i64 wire] => do
    listResult table memory (VectorModel.popFront (← vectorEntries table wire))
  | .pushBack, [.i64 wire, .i64 value] => do
    listResult table memory (VectorModel.pushBack (← vectorEntries table wire) (← readEntry table value))
  | .popBack, [.i64 wire] => do
    listResult table memory (VectorModel.popBack (← vectorEntries table wire))
  | .front, [.i64 wire] => do
    entryResult table memory (VectorModel.front (← vectorEntries table wire))
  | .back, [.i64 wire] => do
    entryResult table memory (VectorModel.back (← vectorEntries table wire))
  | .insert, [.i64 wire, .i64 index, .i64 value] => do
    listResult table memory
      (VectorModel.insert (← vectorEntries table wire) (← readIndex index) (← readEntry table value))
  | .append, [.i64 lhs, .i64 rhs] => do
    listResult table memory (VectorModel.append (← vectorEntries table lhs) (← vectorEntries table rhs))
  | .slice, [.i64 wire, .i64 start, .i64 stop] => do
    listResult table memory
      (VectorModel.slice (← vectorEntries table wire) (← readIndex start) (← readIndex stop))
  | .firstIndex, [.i64 wire, .i64 value] => do
    let index ← VectorModel.firstIndexOf compareEntries (← vectorEntries table wire) (← readEntry table value)
    return (← optionIndex index, table, memory)
  | .lastIndex, [.i64 wire, .i64 value] => do
    let index ← VectorModel.lastIndexOf compareEntries (← vectorEntries table wire) (← readEntry table value)
    return (← optionIndex index, table, memory)
  | .binarySearch, [.i64 wire, .i64 value] => do
    let index ← VectorModel.binarySearch compareEntries (← vectorEntries table wire) (← readEntry table value)
    let word ← (VectorModel.packBinarySearch index).mapError errorTrap
    return (word, table, memory)
  | .newFromMemory, [.i64 start, .i64 count] => do
    allocate table memory (← readFromMemory table memory (← readIndex start) (← readIndex count))
  | .unpackToMemory, [.i64 wire, .i64 start, .i64 count] => do
    let entries ← vectorEntries table wire
    let (updated, next) ← unpackToMemory table memory entries (← readIndex start) (← readIndex count)
    return (Value.fromVoid, next, some updated)
  | .compare, [.i64 lhs, .i64 rhs] => do
    return (← compareWire table lhs rhs, table, memory)
  | _, _ => .error .typeMismatch

def invoke : VM.Host Table := fun imported args memory table =>
  let result : Result := match operation imported with
    | none => .error .unsupportedImport
    | some op => execute table memory op args.toList
  match result with
  | .error error => { result := .error error, memory, state := table }
  | .ok (wire, next, memory) => { result := .ok (some (.i64 wire)), memory, state := next }

@[simp] private theorem read_index_from_u32 (bits : BitVec 32) :
    readIndex (Value.fromU32 bits) = .ok bits.toNat := by
  simp [readIndex, GuestObjects.readU32, Value.fromU32, Value.tryU32,
    Pure.pure, Except.pure, Except.map, Except.mapError]

theorem new_wire (table : Table) (memory : Option MemoryState) (capacity : table.size < 2^31) :
    invoke ⟨"v", "_", 0⟩ #[] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 75)))
        memory
        state := table.push (.vector []) } := by
  simp [invoke, operation, execute, allocate, VectorModel.new, GuestObjects.alloc,
    GuestObjects.Object.tag, capacity, Except.map]

theorem return_inline (table : Table) (value : RuntimeVal) (wire : Word)
    (inlineValue : (Value.rawTag wire).isObject = false) :
    returnEntry table ⟨value, some wire⟩ = .ok (wire, table) := by
  simp [returnEntry, inlineValue]

theorem return_object (table : Table) (value : RuntimeVal) (wire : Word)
    (object : GuestObjects.Object) (objectTag : (Value.rawTag wire).isObject = true)
    (found : GuestObjects.lookup table wire = .ok object) (capacity : table.size < 2^31) :
    returnEntry table ⟨value, some wire⟩ =
      .ok (GuestObjects.reference table.size object.tag, table.push object) := by
  simp [returnEntry, objectTag, found, GuestObjects.alloc, capacity, Except.bind]

theorem read_memory_overflow (table : Table) (memory : Option MemoryState) (start count : Nat)
    (outside : 2^32 ≤ start + 8 * count) :
    readFromMemory table memory start count = .error BytesMemory.objectRangeOverflow := by
  simp [readFromMemory, GuestValueMemory.readWords, GuestValueMemory.range_overflow _ _ _ outside,
    Bind.bind, Except.bind]

theorem unpack_wrong_length (table : Table) (memory : Option MemoryState) (entries : List VectorEntry)
    (start count : Nat) (wrongLength : entries.length ≠ count) :
    unpackToMemory table memory entries start count = .error (.hostError 4 9) := by
  simp [unpackToMemory, wrongLength, Bind.bind, Except.bind]
  rfl

theorem new_from_memory_wire (table : Table) (memory : Option MemoryState)
    (start count : BitVec 32) (entries : List VectorEntry)
    (read : readFromMemory table memory start.toNat count.toNat = .ok entries)
    (capacity : table.size < 2^31) :
    invoke ⟨"v", "g", 0⟩ #[.i64 (Value.fromU32 start), .i64 (Value.fromU32 count)] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 75)))
        memory
        state := table.push (.vector entries) } := by
  simp [invoke, operation, execute, read, allocate, GuestObjects.alloc, GuestObjects.Object.tag,
    capacity, Bind.bind, Except.bind, Except.map]

theorem unpack_wire (table next : Table) (memory : Option MemoryState) (wire : Word)
    (start count : BitVec 32) (entries : List VectorEntry) (updated : MemoryState)
    (found : vectorEntries table wire = .ok entries)
    (unpacked : unpackToMemory table memory entries start.toNat count.toNat = .ok (updated, next)) :
    invoke ⟨"v", "h", 0⟩ #[.i64 wire, .i64 (Value.fromU32 start), .i64 (Value.fromU32 count)]
      memory table =
      { result := .ok (some (.i64 Value.fromVoid)), memory := some updated, state := next } := by
  simp [invoke, operation, execute, found, unpacked, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem compare_wire_order (table : Table) (lhs rhs : Word) (left right : VectorEntry)
    (decodedLeft : readEntry table lhs = .ok left) (decodedRight : readEntry table rhs = .ok right)
    (objectArgument : ((Value.rawTag lhs).isObject || (Value.rawTag rhs).isObject) = true) :
    compareWire table lhs rhs = .ok (orderWord (ValueOrder.compareValues left.value right.value)) := by
  simp [compareWire, decodedLeft, decodedRight, objectArgument,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem compare_wire_two_inline (table : Table) (lhs rhs : Word) (left right : VectorEntry)
    (decodedLeft : readEntry table lhs = .ok left) (decodedRight : readEntry table rhs = .ok right)
    (leftInline : (Value.rawTag lhs).isObject = false)
    (rightInline : (Value.rawTag rhs).isObject = false) :
    compareWire table lhs rhs = .error GuestObjects.unexpectedType := by
  simp [compareWire, decodedLeft, decodedRight, leftInline, rightInline, Bind.bind, Except.bind]
  rfl

end SorobanLean.Host.GuestVector
