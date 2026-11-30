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

def marshalEntries (table : Table) : List VectorEntry → Except Trap (List Word × Table)
  | [] => .ok ([], table)
  | entry :: rest => do
    let (wire, updated) ← returnEntry table entry
    let (wires, next) ← marshalEntries updated rest
    return (wire :: wires, next)

private theorem returned_entry_table (table after : Table) (entry : VectorEntry) (wire : Word)
    (encoded : returnEntry table entry = .ok (wire, after)) :
    after = table ∨ ∃ appended, after = table.push appended := by
  unfold returnEntry at encoded
  split at encoded
  · exact GuestInt256.encoded_table table after entry.value wire encoded
  next _ source _ =>
    split at encoded
    · cases found : GuestObjects.lookup table source with
      | error error => simp [found, Except.bind] at encoded
      | ok object =>
        exact GuestObjects.allocated_table table after object wire (by simpa [found, Except.bind] using encoded)
    · exact Or.inl (Prod.mk.inj (Except.ok.inj encoded)).2.symm

/-- Marshalling adds at most one object per entry and preserves all existing references. -/
theorem marshalled_table (table after : Table) (entries : List VectorEntry) (words : List Word)
    (marshalled : marshalEntries table entries = .ok (words, after)) :
    (table.size ≤ after.size ∧ ∀ index, index < table.size → after[index]? = table[index]?) ∧
      after.size ≤ table.size + entries.length := by
  induction entries generalizing table after words with
  | nil =>
    have same := (Prod.mk.inj (Except.ok.inj marshalled)).2
    subst after
    exact ⟨⟨Nat.le_refl _, fun _ _ => rfl⟩, by simp⟩
  | cons entry rest ih =>
    rw [marshalEntries] at marshalled
    cases first : returnEntry table entry with
    | error error => simp [first, Bind.bind, Except.bind] at marshalled
    | ok pair =>
      obtain ⟨wire, updated⟩ := pair
      cases tail : marshalEntries updated rest with
      | error error => simp [first, tail, Bind.bind, Except.bind] at marshalled
      | ok pair =>
        obtain ⟨wires, final⟩ := pair
        simp only [first, tail, Bind.bind, Except.bind, Pure.pure, Except.pure] at marshalled
        have same : final = after := (Prod.mk.inj (Except.ok.inj marshalled)).2
        subst final
        obtain ⟨⟨size, kept⟩, upper⟩ := ih updated after wires tail
        rcases returned_entry_table table updated entry wire first with rfl | ⟨object, rfl⟩
        · exact ⟨⟨size, kept⟩, by simp only [List.length_cons]; omega⟩
        · simp only [Array.size_push] at size kept upper
          refine ⟨⟨by omega, fun index bound => (kept index (by omega)).trans ?_⟩, ?_⟩
          · simp [Array.getElem?_push, bound, Nat.ne_of_lt bound]
          · simp only [List.length_cons]
            omega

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

/-!
Import-pinned vector replies. Each theorem names `v/*` or `x/0` directly.
The hypotheses are the decoded vector, index, and entry; metering stays outside.
-/

private theorem allocated_vector (table : Table) (memory : Option MemoryState)
    (entries : List VectorEntry) (capacity : table.size < 2^31) :
    allocate table memory entries =
      .ok (GuestObjects.reference table.size 75, table.push (.vector entries), memory) := by
  simp [allocate, GuestObjects.alloc, GuestObjects.Object.tag, capacity, Except.map]

private theorem list_ok (table : Table) (memory : Option MemoryState)
    (entries : List VectorEntry) (capacity : table.size < 2^31) :
    listResult table memory (.ok entries) =
      .ok (GuestObjects.reference table.size 75, table.push (.vector entries), memory) := by
  simp [listResult, allocated_vector table memory entries capacity, Except.mapError,
    Bind.bind, Except.bind]

private theorem list_error (table : Table) (memory : Option MemoryState) (err : VectorModel.Error) :
    listResult table memory (.error err) = .error (errorTrap err) := by
  simp [listResult, errorTrap, Except.mapError, Bind.bind, Except.bind]

private theorem entry_ok (table next : Table) (memory : Option MemoryState)
    (entry : VectorEntry) (wire : Word)
    (returned : returnEntry table entry = .ok (wire, next)) :
    entryResult table memory (.ok entry) = .ok (wire, next, memory) := by
  simp [entryResult, returned, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem entry_error (table : Table) (memory : Option MemoryState) (err : VectorModel.Error) :
    entryResult table memory (.error err) = .error (errorTrap err) := by
  simp [entryResult, errorTrap, Except.mapError, Bind.bind, Except.bind]

private theorem invoke_ok (imported : Import) (op : Operation)
    (table : Table) (memory : Option MemoryState) (args : Array Wasm.Value)
    (wire : Word) (next : Table) (updated : Option MemoryState)
    (dispatch : operation imported = some op)
    (step : execute table memory op args.toList = .ok (wire, next, updated)) :
    invoke imported args memory table =
      { result := .ok (some (.i64 wire)), memory := updated, state := next } := by
  simp [invoke, dispatch, step]

private theorem invoke_trap (imported : Import) (op : Operation)
    (table : Table) (memory : Option MemoryState) (args : Array Wasm.Value) (trap : Trap)
    (dispatch : operation imported = some op)
    (step : execute table memory op args.toList = .error trap) :
    invoke imported args memory table =
      { result := .error trap, memory, state := table } := by
  simp [invoke, dispatch, step]

theorem put_vm (table : Table) (memory : Option MemoryState)
    (handle valueWire : Word) (index : BitVec 32)
    (entries result : List VectorEntry) (entry : VectorEntry)
    (decoded : vectorEntries table handle = .ok entries)
    (decodedEntry : readEntry table valueWire = .ok entry)
    (model : VectorModel.put entries index.toNat entry = .ok result)
    (capacity : table.size < 2^31) :
    invoke ⟨"v", "0", 0⟩ #[.i64 handle, .i64 (Value.fromU32 index), .i64 valueWire] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 75)))
        memory
        state := table.push (.vector result) } := by
  refine invoke_ok ⟨"v", "0", 0⟩ .put table memory _ _ _ _ rfl ?_
  simp [execute, decoded, decodedEntry, model, list_ok table memory result capacity,
    Bind.bind, Except.bind]

theorem put_bad_handle (table : Table) (memory : Option MemoryState)
    (handle valueWire : Word) (index : BitVec 32) (trap : Trap)
    (decoded : vectorEntries table handle = .error trap) :
    invoke ⟨"v", "0", 0⟩ #[.i64 handle, .i64 (Value.fromU32 index), .i64 valueWire] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"v", "0", 0⟩ .put table memory _ trap rfl ?_
  simp [execute, decoded, Bind.bind, Except.bind]

theorem put_bad_index (table : Table) (memory : Option MemoryState)
    (handle indexWire valueWire : Word) (entries : List VectorEntry) (trap : Trap)
    (decoded : vectorEntries table handle = .ok entries)
    (bad : GuestObjects.readU32 indexWire = .error trap) :
    invoke ⟨"v", "0", 0⟩ #[.i64 handle, .i64 indexWire, .i64 valueWire] memory table =
      { result := .error GuestObjects.invalidValue, memory, state := table } := by
  refine invoke_trap ⟨"v", "0", 0⟩ .put table memory _ _ rfl ?_
  simp [execute, decoded, bad, readIndex, Except.map, Except.mapError, Bind.bind, Except.bind]

theorem put_rejected (table : Table) (memory : Option MemoryState)
    (handle valueWire : Word) (index : BitVec 32)
    (entries : List VectorEntry) (entry : VectorEntry) (err : VectorModel.Error)
    (decoded : vectorEntries table handle = .ok entries)
    (decodedEntry : readEntry table valueWire = .ok entry)
    (model : VectorModel.put entries index.toNat entry = .error err) :
    invoke ⟨"v", "0", 0⟩ #[.i64 handle, .i64 (Value.fromU32 index), .i64 valueWire] memory table =
      { result := .error (errorTrap err), memory, state := table } := by
  refine invoke_trap ⟨"v", "0", 0⟩ .put table memory _ _ rfl ?_
  simp [execute, decoded, decodedEntry, model, list_error, Bind.bind, Except.bind]

theorem get_vm (table next : Table) (memory : Option MemoryState)
    (handle : Word) (index : BitVec 32) (entries : List VectorEntry) (entry : VectorEntry)
    (wire : Word) (decoded : vectorEntries table handle = .ok entries)
    (got : VectorModel.get entries index.toNat = .ok entry)
    (returned : returnEntry table entry = .ok (wire, next)) :
    invoke ⟨"v", "1", 0⟩ #[.i64 handle, .i64 (Value.fromU32 index)] memory table =
      { result := .ok (some (.i64 wire)), memory, state := next } := by
  refine invoke_ok ⟨"v", "1", 0⟩ .get table memory _ _ _ _ rfl ?_
  simp [execute, decoded, got, entry_ok table next memory entry wire returned, Bind.bind, Except.bind]

theorem get_bad_handle (table : Table) (memory : Option MemoryState)
    (handle : Word) (index : BitVec 32) (trap : Trap)
    (decoded : vectorEntries table handle = .error trap) :
    invoke ⟨"v", "1", 0⟩ #[.i64 handle, .i64 (Value.fromU32 index)] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"v", "1", 0⟩ .get table memory _ trap rfl ?_
  simp [execute, decoded, Bind.bind, Except.bind]

theorem get_rejected (table : Table) (memory : Option MemoryState)
    (handle : Word) (index : BitVec 32) (entries : List VectorEntry) (err : VectorModel.Error)
    (decoded : vectorEntries table handle = .ok entries)
    (got : VectorModel.get entries index.toNat = .error err) :
    invoke ⟨"v", "1", 0⟩ #[.i64 handle, .i64 (Value.fromU32 index)] memory table =
      { result := .error (errorTrap err), memory, state := table } := by
  refine invoke_trap ⟨"v", "1", 0⟩ .get table memory _ _ rfl ?_
  simp [execute, decoded, got, entry_error, Bind.bind, Except.bind]

theorem del_vm (table : Table) (memory : Option MemoryState)
    (handle : Word) (index : BitVec 32) (entries result : List VectorEntry)
    (decoded : vectorEntries table handle = .ok entries)
    (model : VectorModel.del entries index.toNat = .ok result)
    (capacity : table.size < 2^31) :
    invoke ⟨"v", "2", 0⟩ #[.i64 handle, .i64 (Value.fromU32 index)] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 75)))
        memory
        state := table.push (.vector result) } := by
  refine invoke_ok ⟨"v", "2", 0⟩ .del table memory _ _ _ _ rfl ?_
  simp [execute, decoded, model, list_ok table memory result capacity, Bind.bind, Except.bind]

theorem del_bad_handle (table : Table) (memory : Option MemoryState)
    (handle : Word) (index : BitVec 32) (trap : Trap)
    (decoded : vectorEntries table handle = .error trap) :
    invoke ⟨"v", "2", 0⟩ #[.i64 handle, .i64 (Value.fromU32 index)] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"v", "2", 0⟩ .del table memory _ trap rfl ?_
  simp [execute, decoded, Bind.bind, Except.bind]

theorem del_rejected (table : Table) (memory : Option MemoryState)
    (handle : Word) (index : BitVec 32) (entries : List VectorEntry) (err : VectorModel.Error)
    (decoded : vectorEntries table handle = .ok entries)
    (model : VectorModel.del entries index.toNat = .error err) :
    invoke ⟨"v", "2", 0⟩ #[.i64 handle, .i64 (Value.fromU32 index)] memory table =
      { result := .error (errorTrap err), memory, state := table } := by
  refine invoke_trap ⟨"v", "2", 0⟩ .del table memory _ _ rfl ?_
  simp [execute, decoded, model, list_error, Bind.bind, Except.bind]

theorem len_vm (table : Table) (memory : Option MemoryState)
    (handle : Word) (entries : List VectorEntry) (count : Nat)
    (decoded : vectorEntries table handle = .ok entries)
    (measured : VectorModel.len entries = .ok count) :
    invoke ⟨"v", "3", 0⟩ #[.i64 handle] memory table =
      { result := .ok (some (.i64 (Value.fromU32 (BitVec.ofNat 32 count))))
        memory, state := table } := by
  refine invoke_ok ⟨"v", "3", 0⟩ .len table memory _ _ _ _ rfl ?_
  simp [execute, decoded, measured, Except.mapError, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

theorem len_bad_handle (table : Table) (memory : Option MemoryState)
    (handle : Word) (trap : Trap) (decoded : vectorEntries table handle = .error trap) :
    invoke ⟨"v", "3", 0⟩ #[.i64 handle] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"v", "3", 0⟩ .len table memory _ trap rfl ?_
  simp [execute, decoded, Bind.bind, Except.bind]

theorem len_rejected (table : Table) (memory : Option MemoryState)
    (handle : Word) (entries : List VectorEntry) (err : VectorModel.Error)
    (decoded : vectorEntries table handle = .ok entries)
    (measured : VectorModel.len entries = .error err) :
    invoke ⟨"v", "3", 0⟩ #[.i64 handle] memory table =
      { result := .error (errorTrap err), memory, state := table } := by
  refine invoke_trap ⟨"v", "3", 0⟩ .len table memory _ _ rfl ?_
  simp [execute, decoded, measured, errorTrap, Except.mapError, Bind.bind, Except.bind]

theorem get_bad_index (table : Table) (memory : Option MemoryState)
    (handle indexWire : Word) (entries : List VectorEntry) (trap : Trap)
    (decoded : vectorEntries table handle = .ok entries)
    (bad : GuestObjects.readU32 indexWire = .error trap) :
    invoke ⟨"v", "1", 0⟩ #[.i64 handle, .i64 indexWire] memory table =
      { result := .error GuestObjects.invalidValue, memory, state := table } := by
  refine invoke_trap ⟨"v", "1", 0⟩ .get table memory _ _ rfl ?_
  simp [execute, decoded, bad, readIndex, Except.map, Except.mapError, Bind.bind, Except.bind]

theorem del_bad_index (table : Table) (memory : Option MemoryState)
    (handle indexWire : Word) (entries : List VectorEntry) (trap : Trap)
    (decoded : vectorEntries table handle = .ok entries)
    (bad : GuestObjects.readU32 indexWire = .error trap) :
    invoke ⟨"v", "2", 0⟩ #[.i64 handle, .i64 indexWire] memory table =
      { result := .error GuestObjects.invalidValue, memory, state := table } := by
  refine invoke_trap ⟨"v", "2", 0⟩ .del table memory _ _ rfl ?_
  simp [execute, decoded, bad, readIndex, Except.map, Except.mapError, Bind.bind, Except.bind]

theorem push_front_vm (table : Table) (memory : Option MemoryState)
    (handle valueWire : Word) (entries result : List VectorEntry) (entry : VectorEntry)
    (decoded : vectorEntries table handle = .ok entries)
    (decodedEntry : readEntry table valueWire = .ok entry)
    (model : VectorModel.pushFront entries entry = .ok result)
    (capacity : table.size < 2^31) :
    invoke ⟨"v", "4", 0⟩ #[.i64 handle, .i64 valueWire] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 75)))
        memory
        state := table.push (.vector result) } := by
  refine invoke_ok ⟨"v", "4", 0⟩ .pushFront table memory _ _ _ _ rfl ?_
  simp [execute, decoded, decodedEntry, model, list_ok table memory result capacity,
    Bind.bind, Except.bind]

theorem push_front_bad_handle (table : Table) (memory : Option MemoryState)
    (handle valueWire : Word) (trap : Trap)
    (decoded : vectorEntries table handle = .error trap) :
    invoke ⟨"v", "4", 0⟩ #[.i64 handle, .i64 valueWire] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"v", "4", 0⟩ .pushFront table memory _ trap rfl ?_
  simp [execute, decoded, Bind.bind, Except.bind]

theorem push_front_bad_entry (table : Table) (memory : Option MemoryState)
    (handle valueWire : Word) (entries : List VectorEntry) (trap : Trap)
    (decoded : vectorEntries table handle = .ok entries)
    (bad : readEntry table valueWire = .error trap) :
    invoke ⟨"v", "4", 0⟩ #[.i64 handle, .i64 valueWire] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"v", "4", 0⟩ .pushFront table memory _ trap rfl ?_
  simp [execute, decoded, bad, Bind.bind, Except.bind]

theorem push_front_rejected (table : Table) (memory : Option MemoryState)
    (handle valueWire : Word) (entries : List VectorEntry) (entry : VectorEntry)
    (err : VectorModel.Error) (decoded : vectorEntries table handle = .ok entries)
    (decodedEntry : readEntry table valueWire = .ok entry)
    (model : VectorModel.pushFront entries entry = .error err) :
    invoke ⟨"v", "4", 0⟩ #[.i64 handle, .i64 valueWire] memory table =
      { result := .error (errorTrap err), memory, state := table } := by
  refine invoke_trap ⟨"v", "4", 0⟩ .pushFront table memory _ _ rfl ?_
  simp [execute, decoded, decodedEntry, model, list_error, Bind.bind, Except.bind]

theorem pop_front_vm (table : Table) (memory : Option MemoryState)
    (handle : Word) (entries result : List VectorEntry)
    (decoded : vectorEntries table handle = .ok entries)
    (model : VectorModel.popFront entries = .ok result) (capacity : table.size < 2^31) :
    invoke ⟨"v", "5", 0⟩ #[.i64 handle] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 75)))
        memory
        state := table.push (.vector result) } := by
  refine invoke_ok ⟨"v", "5", 0⟩ .popFront table memory _ _ _ _ rfl ?_
  simp [execute, decoded, model, list_ok table memory result capacity, Bind.bind, Except.bind]

theorem pop_front_bad_handle (table : Table) (memory : Option MemoryState)
    (handle : Word) (trap : Trap) (decoded : vectorEntries table handle = .error trap) :
    invoke ⟨"v", "5", 0⟩ #[.i64 handle] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"v", "5", 0⟩ .popFront table memory _ trap rfl ?_
  simp [execute, decoded, Bind.bind, Except.bind]

theorem pop_front_rejected (table : Table) (memory : Option MemoryState)
    (handle : Word) (entries : List VectorEntry) (err : VectorModel.Error)
    (decoded : vectorEntries table handle = .ok entries)
    (model : VectorModel.popFront entries = .error err) :
    invoke ⟨"v", "5", 0⟩ #[.i64 handle] memory table =
      { result := .error (errorTrap err), memory, state := table } := by
  refine invoke_trap ⟨"v", "5", 0⟩ .popFront table memory _ _ rfl ?_
  simp [execute, decoded, model, list_error, Bind.bind, Except.bind]

theorem push_back_vm (table : Table) (memory : Option MemoryState)
    (handle valueWire : Word) (entries result : List VectorEntry) (entry : VectorEntry)
    (decoded : vectorEntries table handle = .ok entries)
    (decodedEntry : readEntry table valueWire = .ok entry)
    (model : VectorModel.pushBack entries entry = .ok result)
    (capacity : table.size < 2^31) :
    invoke ⟨"v", "6", 0⟩ #[.i64 handle, .i64 valueWire] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 75)))
        memory
        state := table.push (.vector result) } := by
  refine invoke_ok ⟨"v", "6", 0⟩ .pushBack table memory _ _ _ _ rfl ?_
  simp [execute, decoded, decodedEntry, model, list_ok table memory result capacity,
    Bind.bind, Except.bind]

theorem push_back_bad_handle (table : Table) (memory : Option MemoryState)
    (handle valueWire : Word) (trap : Trap)
    (decoded : vectorEntries table handle = .error trap) :
    invoke ⟨"v", "6", 0⟩ #[.i64 handle, .i64 valueWire] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"v", "6", 0⟩ .pushBack table memory _ trap rfl ?_
  simp [execute, decoded, Bind.bind, Except.bind]

theorem push_back_bad_entry (table : Table) (memory : Option MemoryState)
    (handle valueWire : Word) (entries : List VectorEntry) (trap : Trap)
    (decoded : vectorEntries table handle = .ok entries)
    (bad : readEntry table valueWire = .error trap) :
    invoke ⟨"v", "6", 0⟩ #[.i64 handle, .i64 valueWire] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"v", "6", 0⟩ .pushBack table memory _ trap rfl ?_
  simp [execute, decoded, bad, Bind.bind, Except.bind]

theorem push_back_rejected (table : Table) (memory : Option MemoryState)
    (handle valueWire : Word) (entries : List VectorEntry) (entry : VectorEntry)
    (err : VectorModel.Error) (decoded : vectorEntries table handle = .ok entries)
    (decodedEntry : readEntry table valueWire = .ok entry)
    (model : VectorModel.pushBack entries entry = .error err) :
    invoke ⟨"v", "6", 0⟩ #[.i64 handle, .i64 valueWire] memory table =
      { result := .error (errorTrap err), memory, state := table } := by
  refine invoke_trap ⟨"v", "6", 0⟩ .pushBack table memory _ _ rfl ?_
  simp [execute, decoded, decodedEntry, model, list_error, Bind.bind, Except.bind]

theorem pop_back_vm (table : Table) (memory : Option MemoryState)
    (handle : Word) (entries result : List VectorEntry)
    (decoded : vectorEntries table handle = .ok entries)
    (model : VectorModel.popBack entries = .ok result) (capacity : table.size < 2^31) :
    invoke ⟨"v", "7", 0⟩ #[.i64 handle] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 75)))
        memory
        state := table.push (.vector result) } := by
  refine invoke_ok ⟨"v", "7", 0⟩ .popBack table memory _ _ _ _ rfl ?_
  simp [execute, decoded, model, list_ok table memory result capacity, Bind.bind, Except.bind]

theorem pop_back_bad_handle (table : Table) (memory : Option MemoryState)
    (handle : Word) (trap : Trap) (decoded : vectorEntries table handle = .error trap) :
    invoke ⟨"v", "7", 0⟩ #[.i64 handle] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"v", "7", 0⟩ .popBack table memory _ trap rfl ?_
  simp [execute, decoded, Bind.bind, Except.bind]

theorem pop_back_rejected (table : Table) (memory : Option MemoryState)
    (handle : Word) (entries : List VectorEntry) (err : VectorModel.Error)
    (decoded : vectorEntries table handle = .ok entries)
    (model : VectorModel.popBack entries = .error err) :
    invoke ⟨"v", "7", 0⟩ #[.i64 handle] memory table =
      { result := .error (errorTrap err), memory, state := table } := by
  refine invoke_trap ⟨"v", "7", 0⟩ .popBack table memory _ _ rfl ?_
  simp [execute, decoded, model, list_error, Bind.bind, Except.bind]

theorem front_vm (table next : Table) (memory : Option MemoryState)
    (handle : Word) (entries : List VectorEntry) (entry : VectorEntry) (wire : Word)
    (decoded : vectorEntries table handle = .ok entries)
    (got : VectorModel.front entries = .ok entry)
    (returned : returnEntry table entry = .ok (wire, next)) :
    invoke ⟨"v", "8", 0⟩ #[.i64 handle] memory table =
      { result := .ok (some (.i64 wire)), memory, state := next } := by
  refine invoke_ok ⟨"v", "8", 0⟩ .front table memory _ _ _ _ rfl ?_
  simp [execute, decoded, got, entry_ok table next memory entry wire returned, Bind.bind, Except.bind]

theorem front_bad_handle (table : Table) (memory : Option MemoryState)
    (handle : Word) (trap : Trap) (decoded : vectorEntries table handle = .error trap) :
    invoke ⟨"v", "8", 0⟩ #[.i64 handle] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"v", "8", 0⟩ .front table memory _ trap rfl ?_
  simp [execute, decoded, Bind.bind, Except.bind]

theorem front_rejected (table : Table) (memory : Option MemoryState)
    (handle : Word) (entries : List VectorEntry) (err : VectorModel.Error)
    (decoded : vectorEntries table handle = .ok entries)
    (got : VectorModel.front entries = .error err) :
    invoke ⟨"v", "8", 0⟩ #[.i64 handle] memory table =
      { result := .error (errorTrap err), memory, state := table } := by
  refine invoke_trap ⟨"v", "8", 0⟩ .front table memory _ _ rfl ?_
  simp [execute, decoded, got, entry_error, Bind.bind, Except.bind]

theorem back_vm (table next : Table) (memory : Option MemoryState)
    (handle : Word) (entries : List VectorEntry) (entry : VectorEntry) (wire : Word)
    (decoded : vectorEntries table handle = .ok entries)
    (got : VectorModel.back entries = .ok entry)
    (returned : returnEntry table entry = .ok (wire, next)) :
    invoke ⟨"v", "9", 0⟩ #[.i64 handle] memory table =
      { result := .ok (some (.i64 wire)), memory, state := next } := by
  refine invoke_ok ⟨"v", "9", 0⟩ .back table memory _ _ _ _ rfl ?_
  simp [execute, decoded, got, entry_ok table next memory entry wire returned, Bind.bind, Except.bind]

theorem back_bad_handle (table : Table) (memory : Option MemoryState)
    (handle : Word) (trap : Trap) (decoded : vectorEntries table handle = .error trap) :
    invoke ⟨"v", "9", 0⟩ #[.i64 handle] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"v", "9", 0⟩ .back table memory _ trap rfl ?_
  simp [execute, decoded, Bind.bind, Except.bind]

theorem back_rejected (table : Table) (memory : Option MemoryState)
    (handle : Word) (entries : List VectorEntry) (err : VectorModel.Error)
    (decoded : vectorEntries table handle = .ok entries)
    (got : VectorModel.back entries = .error err) :
    invoke ⟨"v", "9", 0⟩ #[.i64 handle] memory table =
      { result := .error (errorTrap err), memory, state := table } := by
  refine invoke_trap ⟨"v", "9", 0⟩ .back table memory _ _ rfl ?_
  simp [execute, decoded, got, entry_error, Bind.bind, Except.bind]

theorem insert_vm (table : Table) (memory : Option MemoryState)
    (handle valueWire : Word) (index : BitVec 32)
    (entries result : List VectorEntry) (entry : VectorEntry)
    (decoded : vectorEntries table handle = .ok entries)
    (decodedEntry : readEntry table valueWire = .ok entry)
    (model : VectorModel.insert entries index.toNat entry = .ok result)
    (capacity : table.size < 2^31) :
    invoke ⟨"v", "a", 0⟩ #[.i64 handle, .i64 (Value.fromU32 index), .i64 valueWire] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 75)))
        memory
        state := table.push (.vector result) } := by
  refine invoke_ok ⟨"v", "a", 0⟩ .insert table memory _ _ _ _ rfl ?_
  simp [execute, decoded, decodedEntry, model, list_ok table memory result capacity,
    Bind.bind, Except.bind]

theorem insert_bad_handle (table : Table) (memory : Option MemoryState)
    (handle valueWire : Word) (index : BitVec 32) (trap : Trap)
    (decoded : vectorEntries table handle = .error trap) :
    invoke ⟨"v", "a", 0⟩ #[.i64 handle, .i64 (Value.fromU32 index), .i64 valueWire] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"v", "a", 0⟩ .insert table memory _ trap rfl ?_
  simp [execute, decoded, Bind.bind, Except.bind]

theorem insert_bad_index (table : Table) (memory : Option MemoryState)
    (handle indexWire valueWire : Word) (entries : List VectorEntry) (trap : Trap)
    (decoded : vectorEntries table handle = .ok entries)
    (bad : GuestObjects.readU32 indexWire = .error trap) :
    invoke ⟨"v", "a", 0⟩ #[.i64 handle, .i64 indexWire, .i64 valueWire] memory table =
      { result := .error GuestObjects.invalidValue, memory, state := table } := by
  refine invoke_trap ⟨"v", "a", 0⟩ .insert table memory _ _ rfl ?_
  simp [execute, decoded, bad, readIndex, Except.map, Except.mapError, Bind.bind, Except.bind]

theorem insert_bad_entry (table : Table) (memory : Option MemoryState)
    (handle valueWire : Word) (index : BitVec 32) (entries : List VectorEntry) (trap : Trap)
    (decoded : vectorEntries table handle = .ok entries)
    (bad : readEntry table valueWire = .error trap) :
    invoke ⟨"v", "a", 0⟩ #[.i64 handle, .i64 (Value.fromU32 index), .i64 valueWire] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"v", "a", 0⟩ .insert table memory _ trap rfl ?_
  simp [execute, decoded, bad, Bind.bind, Except.bind]

theorem insert_rejected (table : Table) (memory : Option MemoryState)
    (handle valueWire : Word) (index : BitVec 32)
    (entries : List VectorEntry) (entry : VectorEntry) (err : VectorModel.Error)
    (decoded : vectorEntries table handle = .ok entries)
    (decodedEntry : readEntry table valueWire = .ok entry)
    (model : VectorModel.insert entries index.toNat entry = .error err) :
    invoke ⟨"v", "a", 0⟩ #[.i64 handle, .i64 (Value.fromU32 index), .i64 valueWire] memory table =
      { result := .error (errorTrap err), memory, state := table } := by
  refine invoke_trap ⟨"v", "a", 0⟩ .insert table memory _ _ rfl ?_
  simp [execute, decoded, decodedEntry, model, list_error, Bind.bind, Except.bind]

theorem append_vm (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (left right result : List VectorEntry)
    (decodedLeft : vectorEntries table lhs = .ok left)
    (decodedRight : vectorEntries table rhs = .ok right)
    (model : VectorModel.append left right = .ok result) (capacity : table.size < 2^31) :
    invoke ⟨"v", "b", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 75)))
        memory
        state := table.push (.vector result) } := by
  refine invoke_ok ⟨"v", "b", 0⟩ .append table memory _ _ _ _ rfl ?_
  simp [execute, decodedLeft, decodedRight, model, list_ok table memory result capacity,
    Bind.bind, Except.bind]

theorem append_bad_handle (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (trap : Trap) (decoded : vectorEntries table lhs = .error trap) :
    invoke ⟨"v", "b", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"v", "b", 0⟩ .append table memory _ trap rfl ?_
  simp [execute, decoded, Bind.bind, Except.bind]

theorem append_bad_right (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (left : List VectorEntry) (trap : Trap)
    (decodedLeft : vectorEntries table lhs = .ok left)
    (decodedRight : vectorEntries table rhs = .error trap) :
    invoke ⟨"v", "b", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"v", "b", 0⟩ .append table memory _ trap rfl ?_
  simp [execute, decodedLeft, decodedRight, Bind.bind, Except.bind]

theorem append_rejected (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (left right : List VectorEntry) (err : VectorModel.Error)
    (decodedLeft : vectorEntries table lhs = .ok left)
    (decodedRight : vectorEntries table rhs = .ok right)
    (model : VectorModel.append left right = .error err) :
    invoke ⟨"v", "b", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      { result := .error (errorTrap err), memory, state := table } := by
  refine invoke_trap ⟨"v", "b", 0⟩ .append table memory _ _ rfl ?_
  simp [execute, decodedLeft, decodedRight, model, list_error, Bind.bind, Except.bind]

theorem slice_vm (table : Table) (memory : Option MemoryState)
    (handle : Word) (start stop : BitVec 32) (entries result : List VectorEntry)
    (decoded : vectorEntries table handle = .ok entries)
    (model : VectorModel.slice entries start.toNat stop.toNat = .ok result)
    (capacity : table.size < 2^31) :
    invoke ⟨"v", "c", 0⟩ #[.i64 handle, .i64 (Value.fromU32 start), .i64 (Value.fromU32 stop)]
        memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 75)))
        memory
        state := table.push (.vector result) } := by
  refine invoke_ok ⟨"v", "c", 0⟩ .slice table memory _ _ _ _ rfl ?_
  simp [execute, decoded, model, list_ok table memory result capacity, Bind.bind, Except.bind]

theorem slice_bad_handle (table : Table) (memory : Option MemoryState)
    (handle : Word) (start stop : BitVec 32) (trap : Trap)
    (decoded : vectorEntries table handle = .error trap) :
    invoke ⟨"v", "c", 0⟩ #[.i64 handle, .i64 (Value.fromU32 start), .i64 (Value.fromU32 stop)]
        memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"v", "c", 0⟩ .slice table memory _ trap rfl ?_
  simp [execute, decoded, Bind.bind, Except.bind]

theorem slice_bad_index (table : Table) (memory : Option MemoryState)
    (handle startWire stopWire : Word) (entries : List VectorEntry) (trap : Trap)
    (decoded : vectorEntries table handle = .ok entries)
    (bad : GuestObjects.readU32 startWire = .error trap) :
    invoke ⟨"v", "c", 0⟩ #[.i64 handle, .i64 startWire, .i64 stopWire] memory table =
      { result := .error GuestObjects.invalidValue, memory, state := table } := by
  refine invoke_trap ⟨"v", "c", 0⟩ .slice table memory _ _ rfl ?_
  simp [execute, decoded, bad, readIndex, Except.map, Except.mapError, Bind.bind, Except.bind]

theorem slice_rejected (table : Table) (memory : Option MemoryState)
    (handle : Word) (start stop : BitVec 32) (entries : List VectorEntry)
    (err : VectorModel.Error) (decoded : vectorEntries table handle = .ok entries)
    (model : VectorModel.slice entries start.toNat stop.toNat = .error err) :
    invoke ⟨"v", "c", 0⟩ #[.i64 handle, .i64 (Value.fromU32 start), .i64 (Value.fromU32 stop)]
        memory table =
      { result := .error (errorTrap err), memory, state := table } := by
  refine invoke_trap ⟨"v", "c", 0⟩ .slice table memory _ _ rfl ?_
  simp [execute, decoded, model, list_error, Bind.bind, Except.bind]

private theorem host_compare (a b : VectorEntry) :
    compareEntries a b = .ok (ValueOrder.compareValues a.value b.value) := rfl

theorem first_index_vm (table : Table) (memory : Option MemoryState)
    (handle valueWire : Word) (entries : List VectorEntry) (entry : VectorEntry)
    (located : Option Nat) (decoded : vectorEntries table handle = .ok entries)
    (decodedEntry : readEntry table valueWire = .ok entry)
    (found : VectorModel.firstIndexOf
        (fun needle probe =>
        (.ok (ValueOrder.compareValues needle.value probe.value) : Except Trap Ordering))
        entries entry = .ok located)
    (fits : ∀ index, located = some index → index < 2^32) :
    invoke ⟨"v", "d", 0⟩ #[.i64 handle, .i64 valueWire] memory table =
      { result := .ok (some (.i64 (match located with
          | none => Value.fromVoid
          | some index => Value.fromU32 (BitVec.ofNat 32 index))))
        memory
        state := table } := by
  have compare_eq : compareEntries =
      (fun needle probe =>
        (.ok (ValueOrder.compareValues needle.value probe.value) : Except Trap Ordering)) := by
    funext needle probe
    exact host_compare needle probe
  cases located with
  | none =>
    refine invoke_ok ⟨"v", "d", 0⟩ .firstIndex table memory _ _ _ _ rfl ?_
    simp only [execute, decoded, decodedEntry, compare_eq, Bind.bind, Except.bind]
    rw [found]
    simp [optionIndex, Pure.pure, Except.pure]
  | some index =>
    have bound : index < 2^32 := fits index rfl
    refine invoke_ok ⟨"v", "d", 0⟩ .firstIndex table memory _ _ _ _ rfl ?_
    simp only [execute, decoded, decodedEntry, compare_eq, Bind.bind, Except.bind]
    rw [found]
    simp [optionIndex, bound, Pure.pure, Except.pure]

theorem first_index_bad_handle (table : Table) (memory : Option MemoryState)
    (handle valueWire : Word) (trap : Trap)
    (decoded : vectorEntries table handle = .error trap) :
    invoke ⟨"v", "d", 0⟩ #[.i64 handle, .i64 valueWire] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"v", "d", 0⟩ .firstIndex table memory _ trap rfl ?_
  simp [execute, decoded, Bind.bind, Except.bind]

theorem first_index_bad_entry (table : Table) (memory : Option MemoryState)
    (handle valueWire : Word) (entries : List VectorEntry) (trap : Trap)
    (decoded : vectorEntries table handle = .ok entries)
    (bad : readEntry table valueWire = .error trap) :
    invoke ⟨"v", "d", 0⟩ #[.i64 handle, .i64 valueWire] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"v", "d", 0⟩ .firstIndex table memory _ trap rfl ?_
  simp [execute, decoded, bad, Bind.bind, Except.bind]

theorem first_index_overflow (table : Table) (memory : Option MemoryState)
    (handle valueWire : Word) (entries : List VectorEntry) (entry : VectorEntry) (index : Nat)
    (decoded : vectorEntries table handle = .ok entries)
    (decodedEntry : readEntry table valueWire = .ok entry)
    (found : VectorModel.firstIndexOf
        (fun needle probe =>
        (.ok (ValueOrder.compareValues needle.value probe.value) : Except Trap Ordering))
        entries entry = .ok (some index))
    (overflow : 2^32 ≤ index) :
    invoke ⟨"v", "d", 0⟩ #[.i64 handle, .i64 valueWire] memory table =
      { result := .error (.hostError 8 0), memory, state := table } := by
  have compare_eq : compareEntries =
      (fun needle probe =>
        (.ok (ValueOrder.compareValues needle.value probe.value) : Except Trap Ordering)) := by
    funext needle probe
    exact host_compare needle probe
  have outside : ¬ index < 2^32 := Nat.not_lt.mpr overflow
  refine invoke_trap ⟨"v", "d", 0⟩ .firstIndex table memory _ _ rfl ?_
  simp only [execute, decoded, decodedEntry, compare_eq, Bind.bind, Except.bind]
  rw [found]
  simp [optionIndex, outside]

theorem last_index_vm (table : Table) (memory : Option MemoryState)
    (handle valueWire : Word) (entries : List VectorEntry) (entry : VectorEntry)
    (located : Option Nat) (decoded : vectorEntries table handle = .ok entries)
    (decodedEntry : readEntry table valueWire = .ok entry)
    (found : VectorModel.lastIndexOf
        (fun needle probe =>
        (.ok (ValueOrder.compareValues needle.value probe.value) : Except Trap Ordering))
        entries entry = .ok located)
    (fits : ∀ index, located = some index → index < 2^32) :
    invoke ⟨"v", "e", 0⟩ #[.i64 handle, .i64 valueWire] memory table =
      { result := .ok (some (.i64 (match located with
          | none => Value.fromVoid
          | some index => Value.fromU32 (BitVec.ofNat 32 index))))
        memory
        state := table } := by
  have compare_eq : compareEntries =
      (fun needle probe =>
        (.ok (ValueOrder.compareValues needle.value probe.value) : Except Trap Ordering)) := by
    funext needle probe
    exact host_compare needle probe
  cases located with
  | none =>
    refine invoke_ok ⟨"v", "e", 0⟩ .lastIndex table memory _ _ _ _ rfl ?_
    simp only [execute, decoded, decodedEntry, compare_eq, Bind.bind, Except.bind]
    rw [found]
    simp [optionIndex, Pure.pure, Except.pure]
  | some index =>
    have bound : index < 2^32 := fits index rfl
    refine invoke_ok ⟨"v", "e", 0⟩ .lastIndex table memory _ _ _ _ rfl ?_
    simp only [execute, decoded, decodedEntry, compare_eq, Bind.bind, Except.bind]
    rw [found]
    simp [optionIndex, bound, Pure.pure, Except.pure]

theorem last_index_bad_handle (table : Table) (memory : Option MemoryState)
    (handle valueWire : Word) (trap : Trap)
    (decoded : vectorEntries table handle = .error trap) :
    invoke ⟨"v", "e", 0⟩ #[.i64 handle, .i64 valueWire] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"v", "e", 0⟩ .lastIndex table memory _ trap rfl ?_
  simp [execute, decoded, Bind.bind, Except.bind]

theorem last_index_bad_entry (table : Table) (memory : Option MemoryState)
    (handle valueWire : Word) (entries : List VectorEntry) (trap : Trap)
    (decoded : vectorEntries table handle = .ok entries)
    (bad : readEntry table valueWire = .error trap) :
    invoke ⟨"v", "e", 0⟩ #[.i64 handle, .i64 valueWire] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"v", "e", 0⟩ .lastIndex table memory _ trap rfl ?_
  simp [execute, decoded, bad, Bind.bind, Except.bind]

theorem last_index_overflow (table : Table) (memory : Option MemoryState)
    (handle valueWire : Word) (entries : List VectorEntry) (entry : VectorEntry) (index : Nat)
    (decoded : vectorEntries table handle = .ok entries)
    (decodedEntry : readEntry table valueWire = .ok entry)
    (found : VectorModel.lastIndexOf
        (fun needle probe =>
        (.ok (ValueOrder.compareValues needle.value probe.value) : Except Trap Ordering))
        entries entry = .ok (some index))
    (overflow : 2^32 ≤ index) :
    invoke ⟨"v", "e", 0⟩ #[.i64 handle, .i64 valueWire] memory table =
      { result := .error (.hostError 8 0), memory, state := table } := by
  have compare_eq : compareEntries =
      (fun needle probe =>
        (.ok (ValueOrder.compareValues needle.value probe.value) : Except Trap Ordering)) := by
    funext needle probe
    exact host_compare needle probe
  have outside : ¬ index < 2^32 := Nat.not_lt.mpr overflow
  refine invoke_trap ⟨"v", "e", 0⟩ .lastIndex table memory _ _ rfl ?_
  simp only [execute, decoded, decodedEntry, compare_eq, Bind.bind, Except.bind]
  rw [found]
  simp [optionIndex, outside]

theorem binary_search_vm (table : Table) (memory : Option MemoryState)
    (handle valueWire : Word) (entries : List VectorEntry) (entry : VectorEntry)
    (hit : VectorModel.SearchResult) (word : Word)
    (decoded : vectorEntries table handle = .ok entries)
    (decodedEntry : readEntry table valueWire = .ok entry)
    (searched : VectorModel.binarySearch
        (fun probe needle =>
        (.ok (ValueOrder.compareValues probe.value needle.value) : Except Trap Ordering))
        entries entry = .ok hit)
    (packed : VectorModel.packBinarySearch hit = .ok word) :
    invoke ⟨"v", "f", 0⟩ #[.i64 handle, .i64 valueWire] memory table =
      { result := .ok (some (.i64 word)), memory, state := table } := by
  have compare_eq : compareEntries =
      (fun probe needle =>
        (.ok (ValueOrder.compareValues probe.value needle.value) : Except Trap Ordering)) := by
    funext probe needle
    exact host_compare probe needle
  refine invoke_ok ⟨"v", "f", 0⟩ .binarySearch table memory _ _ _ _ rfl ?_
  simp only [execute, decoded, decodedEntry, compare_eq, Bind.bind, Except.bind]
  rw [searched]
  simp [packed, Except.mapError, Pure.pure, Except.pure]

theorem binary_search_bad_handle (table : Table) (memory : Option MemoryState)
    (handle valueWire : Word) (trap : Trap)
    (decoded : vectorEntries table handle = .error trap) :
    invoke ⟨"v", "f", 0⟩ #[.i64 handle, .i64 valueWire] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"v", "f", 0⟩ .binarySearch table memory _ trap rfl ?_
  simp [execute, decoded, Bind.bind, Except.bind]

theorem binary_search_bad_entry (table : Table) (memory : Option MemoryState)
    (handle valueWire : Word) (entries : List VectorEntry) (trap : Trap)
    (decoded : vectorEntries table handle = .ok entries)
    (bad : readEntry table valueWire = .error trap) :
    invoke ⟨"v", "f", 0⟩ #[.i64 handle, .i64 valueWire] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"v", "f", 0⟩ .binarySearch table memory _ trap rfl ?_
  simp [execute, decoded, bad, Bind.bind, Except.bind]

theorem binary_search_rejected (table : Table) (memory : Option MemoryState)
    (handle valueWire : Word) (entries : List VectorEntry) (entry : VectorEntry)
    (hit : VectorModel.SearchResult) (err : VectorModel.Error)
    (decoded : vectorEntries table handle = .ok entries)
    (decodedEntry : readEntry table valueWire = .ok entry)
    (searched : VectorModel.binarySearch
        (fun probe needle =>
        (.ok (ValueOrder.compareValues probe.value needle.value) : Except Trap Ordering))
        entries entry = .ok hit)
    (packed : VectorModel.packBinarySearch hit = .error err) :
    invoke ⟨"v", "f", 0⟩ #[.i64 handle, .i64 valueWire] memory table =
      { result := .error (errorTrap err), memory, state := table } := by
  have compare_eq : compareEntries =
      (fun probe needle =>
        (.ok (ValueOrder.compareValues probe.value needle.value) : Except Trap Ordering)) := by
    funext probe needle
    exact host_compare probe needle
  refine invoke_trap ⟨"v", "f", 0⟩ .binarySearch table memory _ _ rfl ?_
  simp only [execute, decoded, decodedEntry, compare_eq, Bind.bind, Except.bind]
  rw [searched]
  simp [packed, errorTrap, Except.mapError]

theorem new_from_memory_error (table : Table) (memory : Option MemoryState)
    (start count : BitVec 32) (trap : Trap)
    (read : readFromMemory table memory start.toNat count.toNat = .error trap) :
    invoke ⟨"v", "g", 0⟩ #[.i64 (Value.fromU32 start), .i64 (Value.fromU32 count)] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"v", "g", 0⟩ .newFromMemory table memory _ trap rfl ?_
  simp [execute, read, Bind.bind, Except.bind]

theorem new_from_memory_bad_start (table : Table) (memory : Option MemoryState)
    (start : Word) (count : BitVec 32) (trap : Trap)
    (bad : GuestObjects.readU32 start = .error trap) :
    invoke ⟨"v", "g", 0⟩ #[.i64 start, .i64 (Value.fromU32 count)] memory table =
      { result := .error GuestObjects.invalidValue, memory, state := table } := by
  refine invoke_trap ⟨"v", "g", 0⟩ .newFromMemory table memory _ _ rfl ?_
  simp [execute, bad, readIndex, Except.map, Except.mapError, Bind.bind, Except.bind]

theorem unpack_bad_handle (table : Table) (memory : Option MemoryState)
    (wire : Word) (start count : BitVec 32) (trap : Trap)
    (decoded : vectorEntries table wire = .error trap) :
    invoke ⟨"v", "h", 0⟩ #[.i64 wire, .i64 (Value.fromU32 start), .i64 (Value.fromU32 count)]
        memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"v", "h", 0⟩ .unpackToMemory table memory _ trap rfl ?_
  simp [execute, decoded, Bind.bind, Except.bind]

theorem unpack_error (table : Table) (memory : Option MemoryState)
    (wire : Word) (start count : BitVec 32) (entries : List VectorEntry) (trap : Trap)
    (decoded : vectorEntries table wire = .ok entries)
    (unpacked : unpackToMemory table memory entries start.toNat count.toNat = .error trap) :
    invoke ⟨"v", "h", 0⟩ #[.i64 wire, .i64 (Value.fromU32 start), .i64 (Value.fromU32 count)]
        memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"v", "h", 0⟩ .unpackToMemory table memory _ trap rfl ?_
  simp [execute, decoded, unpacked, Bind.bind, Except.bind]

theorem compare_vm (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (left right : VectorEntry)
    (decodedLeft : readEntry table lhs = .ok left)
    (decodedRight : readEntry table rhs = .ok right)
    (objectArgument : ((Value.rawTag lhs).isObject || (Value.rawTag rhs).isObject) = true) :
    invoke ⟨"x", "0", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      { result := .ok (some (.i64 (orderWord (ValueOrder.compareValues left.value right.value))))
        memory
        state := table } := by
  have ordered :=
    compare_wire_order table lhs rhs left right decodedLeft decodedRight objectArgument
  refine invoke_ok ⟨"x", "0", 0⟩ .compare table memory _ _ _ _ rfl ?_
  simp [execute, ordered, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem compare_bad_entry (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (trap : Trap) (decodedLeft : readEntry table lhs = .error trap) :
    invoke ⟨"x", "0", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"x", "0", 0⟩ .compare table memory _ trap rfl ?_
  simp [execute, compareWire, decodedLeft, Bind.bind, Except.bind]

theorem compare_two_inline (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (left right : VectorEntry)
    (decodedLeft : readEntry table lhs = .ok left)
    (decodedRight : readEntry table rhs = .ok right)
    (leftInline : (Value.rawTag lhs).isObject = false)
    (rightInline : (Value.rawTag rhs).isObject = false) :
    invoke ⟨"x", "0", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      { result := .error GuestObjects.unexpectedType, memory, state := table } := by
  have rejected :=
    compare_wire_two_inline table lhs rhs left right decodedLeft decodedRight leftInline rightInline
  refine invoke_trap ⟨"x", "0", 0⟩ .compare table memory _ _ rfl ?_
  simp [execute, rejected, Bind.bind, Except.bind]

end SorobanLean.Host.GuestVector
