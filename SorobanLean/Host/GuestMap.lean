import SorobanLean.Host.GuestStorage
import SorobanLean.Host.GuestVector

namespace SorobanLean.Host.GuestMap

open SorobanLean.Wasm
open GuestObjects (Table VectorEntry Word mapEntries)

abbrev Entries := MapModel.Entries VectorEntry VectorEntry

inductive Operation where
  | new | put | get | del | len | has | keyByPos | valByPos | keys | values
  | newFromMemory (sparse : Bool)
  | unpackToMemory (sparse : Bool)

def operation (imported : Import) : Option Operation :=
  match imported.moduleName, imported.fieldName with
  | "m", "_" => some .new
  | "m", "0" => some .put
  | "m", "1" => some .get
  | "m", "2" => some .del
  | "m", "3" => some .len
  | "m", "4" => some .has
  | "m", "5" => some .keyByPos
  | "m", "6" => some .valByPos
  | "m", "7" => some .keys
  | "m", "8" => some .values
  | "m", "9" => some (.newFromMemory false)
  | "m", "a" => some (.unpackToMemory false)
  | "m", "b" => some (.newFromMemory true)
  | "m", "c" => some (.unpackToMemory true)
  | _, _ => none

private def Operation.arity : Operation → Nat
  | .new => 0
  | .len | .keys | .values => 1
  | .put | .newFromMemory _ => 3
  | .unpackToMemory _ => 4
  | _ => 2

private def checkGate (wasm : Module) : Operation → Except Trap Unit
  | .newFromMemory true | .unpackToMemory true => do
    let version ← (SorobanMeta.check wasm).mapError fun error =>
      .hostError error.scError.1 error.scError.2
    if version.protocol < 28 then throw (.hostError 1 6)
  | _ => .ok ()

def supports (imported : Import) : Bool := (operation imported).isSome

def linkImport (wasm : Module) (imported : Import) : Except Trap Unit := do
  let some op := operation imported | throw .unsupportedImport
  checkGate wasm op
  let some signature := wasm.types[imported.typeIndex]? | throw .badIndex
  unless signature.params == Array.replicate op.arity .i64 && signature.result == some .i64 do
    throw .typeMismatch

def compareKey (a b : VectorEntry) : Except Trap Ordering :=
  .ok (ValueOrder.compareValues a.value b.value)

theorem lookup_after_put {entries next : Entries} {key value : VectorEntry}
    (updated : MapModel.put compareKey entries key value = .ok next) :
    MapModel.get compareKey next key = .ok value := by
  apply MapModel.get_put_same _ _ _ updated
  · intro a b c first second
    simp only [compareKey, Except.ok.injEq] at first second ⊢
    exact ValueOrder.compareValues_lt_trans a.value b.value c.value first second
  · intro key
    simp [compareKey]
  · intro a b increasing
    simp only [compareKey, Except.ok.injEq] at increasing ⊢
    rw [← ValueOrder.compareValues_swap, increasing]
    rfl

private def readIndex (wire : Word) : Except Trap Nat := (GuestStorage.decodeU32 wire).map UInt32.toNat

def sparseEntries (entries : Entries) : Entries :=
  entries.filter fun (_, value) => decide (value.value ≠ .void)

/-- Both dense and sparse constructors check the order of every supplied key. -/
def fromKeysAndValues (keys values : List VectorEntry) (sparse : Bool) : Except Trap Entries := do
  unless keys.length == values.length do throw (.hostError 4 9)
  let ordered ← (MapModel.fromSorted compareKey (keys.zip values)).mapError GuestObjects.mapError
  return if sparse then sparseEntries ordered else ordered

/-- Sparse construction checks each key before checking the matching value. -/
private def readSparseValues (table : Table) :
    List VectorEntry → List Word → Option VectorEntry → Except Trap (List VectorEntry)
  | [], [], _ => .ok []
  | key :: keys, word :: words, previous => do
    if let some before := previous then
      unless (← compareKey before key) == .lt do throw (.hostError 4 2)
    let value ← GuestVector.readEntry table word
    return value :: (← readSparseValues table keys words (some key))
  | _, _, _ => .error (.hostError 4 9)

def fromMemory (table : Table) (memory : Option MemoryState) (keysAt valuesAt count : Nat)
    (sparse : Bool) : Except Trap Entries := do
  let some memory := memory | throw BytesMemory.memoryMissing
  let keys ← SymbolCodec.scanSlices (fun index => do
    let bytes ← SymbolCodec.readSliceDescriptor memory keysAt index
    let _ ← SymbolCodec.encode bytes
    return ⟨RuntimeVal.symbol bytes, none⟩) 0 count
  let words ← GuestValueMemory.readWords (some memory) valuesAt count
  -- The host resolves all relative references before processing key/value pairs.
  for word in words do
    if (Value.rawTag word).isObject then
      let _ ← GuestObjects.lookup table word
      pure ()
  if sparse then
    let values ← readSparseValues table keys words none
    (MapModel.fromSorted compareKey (sparseEntries (keys.zip values))).mapError GuestObjects.mapError
  else
    let values ← words.mapM (GuestVector.readEntry table)
    fromKeysAndValues keys values false

private def symbolBytes (entry : VectorEntry) : Except Trap ByteArray :=
  match entry.value with
  | .symbol bytes => .ok bytes
  | _ => .error GuestObjects.unexpectedType

/-- Follow the native merge over the sorted symbol keys. Dense queries have to
    match the next key. Sparse queries can skip keys and return Void for misses. -/
def matchKey (sparse : Bool) (query : ByteArray) : Entries → Except Trap (VectorEntry × Entries)
  | [] => .ok (⟨.void, none⟩, [])
  | (key, value) :: rest => do
    match compare (← symbolBytes key) query with
    | .eq => return (value, rest)
    | .lt =>
      if sparse then matchKey sparse query rest else .error (.hostError 4 2)
    | .gt =>
      if sparse then return (⟨.void, none⟩, (key, value) :: rest)
      else throw (.hostError 4 2)

private def matchQueries (memory : MemoryState) (keysAt : Nat) (sparse : Bool) :
    Nat → Nat → Option ByteArray → Entries → Except Trap (List VectorEntry)
  | 0, _, _, entries => do
    for (key, _) in entries do
      let _ ← symbolBytes key
      pure ()
    return []
  | remaining + 1, index, previous, entries => do
    let query ← SymbolCodec.readSliceDescriptor memory keysAt index
    if let some key := previous then
      unless compare key query == .lt do throw (.hostError 4 2)
    let (value, rest) ← matchKey sparse query entries
    return value :: (← matchQueries memory keysAt sparse remaining (index + 1) (some query) rest)

def unpackToMemory (table : Table) (memory : Option MemoryState) (entries : Entries)
    (keysAt valuesAt count : Nat) (sparse : Bool) : Except Trap (MemoryState × Table) := do
  let some memory := memory | throw BytesMemory.memoryMissing
  unless sparse || entries.length == count do throw (.hostError 4 9)
  let values ← matchQueries memory keysAt sparse count 0 none entries
  let _ ← GuestValueMemory.checkRange (some memory) valuesAt count
  let (words, next) ← GuestVector.marshalEntries table values
  return (GuestValueMemory.writeWords memory valuesAt words, next)

private abbrev Result := Except Trap (Word × Table × Option MemoryState)

private def allocate (table : Table) (memory : Option MemoryState) (object : GuestObjects.Object) :
    Result :=
  (GuestObjects.alloc table object).map fun (wire, next) => (wire, next, memory)

private def returnMap (table : Table) (memory : Option MemoryState)
    (result : Except (MapModel.Error Trap) Entries) : Result := do
  allocate table memory (.map (← result.mapError GuestObjects.mapError))

private def returnValue (table : Table) (memory : Option MemoryState)
    (result : Except (MapModel.Error Trap) VectorEntry) : Result := do
  let value ← result.mapError GuestObjects.mapError
  let (wire, next) ← GuestVector.returnEntry table value
  return (wire, next, memory)

private def execute (table : Table) (memory : Option MemoryState) :
    Operation → List Wasm.Value → Result
  | .new, [] => allocate table memory (.map MapModel.new)
  | .put, [.i64 wire, .i64 key, .i64 value] => do
    returnMap table memory (MapModel.put compareKey (← mapEntries table wire)
      (← GuestVector.readEntry table key) (← GuestVector.readEntry table value))
  | .get, [.i64 wire, .i64 key] => do
    returnValue table memory
      (MapModel.get compareKey (← mapEntries table wire) (← GuestVector.readEntry table key))
  | .del, [.i64 wire, .i64 key] => do
    returnMap table memory
      (MapModel.del compareKey (← mapEntries table wire) (← GuestVector.readEntry table key))
  | .len, [.i64 wire] => do
    let count ← (MapModel.len (← mapEntries table wire)).mapError GuestObjects.mapError
    return (Value.fromU32 (BitVec.ofNat 32 count), table, memory)
  | .has, [.i64 wire, .i64 key] => do
    let found ← (MapModel.has compareKey (← mapEntries table wire) (← GuestVector.readEntry table key))
      |>.mapError GuestObjects.mapError
    return (Value.fromBool found, table, memory)
  | .keyByPos, [.i64 wire, .i64 index] => do
    returnValue table memory (MapModel.keyByPos (← mapEntries table wire) (← readIndex index))
  | .valByPos, [.i64 wire, .i64 index] => do
    returnValue table memory (MapModel.valByPos (← mapEntries table wire) (← readIndex index))
  | .keys, [.i64 wire] => do
    allocate table memory (.vector (MapModel.keys (← mapEntries table wire)))
  | .values, [.i64 wire] => do
    allocate table memory (.vector (MapModel.values (← mapEntries table wire)))
  | .newFromMemory sparse, [.i64 keys, .i64 values, .i64 count] => do
    let entries ← fromMemory table memory (← readIndex keys) (← readIndex values)
      (← readIndex count) sparse
    allocate table memory (.map entries)
  | .unpackToMemory sparse, [.i64 wire, .i64 keys, .i64 values, .i64 count] => do
    let entries ← mapEntries table wire
    let (updated, next) ← unpackToMemory table memory entries (← readIndex keys) (← readIndex values)
      (← readIndex count) sparse
    return (Value.fromVoid, next, some updated)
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
  simp [readIndex, GuestStorage.decodeU32, Value.fromU32, Value.tryU32, Except.map]

theorem dense_constructor (keys values : List VectorEntry)
    (sizes : keys.length = values.length)
    (ordered : MapModel.fromSorted compareKey (keys.zip values) = .ok (keys.zip values)) :
    fromKeysAndValues keys values false = .ok (keys.zip values) := by
  simp [fromKeysAndValues, sizes, ordered, Except.mapError, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

theorem sparse_constructor (keys values : List VectorEntry)
    (sizes : keys.length = values.length)
    (ordered : MapModel.fromSorted compareKey (keys.zip values) = .ok (keys.zip values)) :
    fromKeysAndValues keys values true = .ok (sparseEntries (keys.zip values)) := by
  simp [fromKeysAndValues, sizes, ordered, Except.mapError, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

theorem sparse_constructor_filters_void (entries : Entries) (entry : VectorEntry × VectorEntry) :
    entry ∈ sparseEntries entries ↔ entry ∈ entries ∧ entry.2.value ≠ .void := by
  simp [sparseEntries]

theorem sparse_checks_key_before_value (table : Table)
    (before key : VectorEntry) (keys : List VectorEntry) (word : Word) (words : List Word)
    (unordered : ValueOrder.compareValues before.value key.value ≠ .lt) :
    readSparseValues table (key :: keys) (word :: words) (some before) =
      .error (.hostError 4 2) := by
  simp [readSparseValues, compareKey, unordered, Bind.bind, Except.bind]
  rfl

theorem sparse_preserves_key_order (entries : Entries)
    (ordered : entries.Pairwise (MapModel.KeyLt compareKey)) :
    (sparseEntries entries).Pairwise (MapModel.KeyLt compareKey) := by
  exact ordered.filter _

theorem dense_unpack_size_error (table : Table) (memory : MemoryState) (entries : Entries)
    (keysAt valuesAt count : Nat) (wrongSize : entries.length ≠ count) :
    unpackToMemory table (some memory) entries keysAt valuesAt count false =
      .error (.hostError 4 9) := by
  simp [unpackToMemory, wrongSize, Bind.bind, Except.bind]
  rfl

theorem match_key_exact (sparse : Bool) (query : ByteArray) (source : Option Word)
    (value : VectorEntry) (rest : Entries) :
    matchKey sparse query ((⟨.symbol query, source⟩, value) :: rest) = .ok (value, rest) := by
  simp [matchKey, symbolBytes, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem match_key_sparse_missing (key query : ByteArray) (source : Option Word)
    (value : VectorEntry) (rest : Entries) (earlier : compare key query = .gt) :
    matchKey true query ((⟨.symbol key, source⟩, value) :: rest) =
      .ok (⟨.void, none⟩, (⟨.symbol key, source⟩, value) :: rest) := by
  simp [matchKey, symbolBytes, earlier, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem match_key_sparse_skip (key query : ByteArray) (source : Option Word)
    (value : VectorEntry) (rest : Entries) (later : compare key query = .lt) :
    matchKey true query ((⟨.symbol key, source⟩, value) :: rest) = matchKey true query rest := by
  simp [matchKey, symbolBytes, later, Bind.bind, Except.bind]

theorem new_from_memory_wire (table : Table) (memory : Option MemoryState) (sparse : Bool)
    (imported : Import) (keysAt valuesAt count : BitVec 32) (entries : Entries)
    (selected : operation imported = some (.newFromMemory sparse))
    (read : fromMemory table memory keysAt.toNat valuesAt.toNat count.toNat sparse = .ok entries)
    (capacity : table.size < 2^31) :
    invoke imported #[.i64 (Value.fromU32 keysAt), .i64 (Value.fromU32 valuesAt),
      .i64 (Value.fromU32 count)] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 76)))
        memory
        state := table.push (.map entries) } := by
  simp [invoke, selected, execute, read, allocate, GuestObjects.alloc, GuestObjects.Object.tag,
    capacity, Bind.bind, Except.bind, Except.map]

theorem unpack_to_memory_wire (table next : Table) (memory : Option MemoryState) (sparse : Bool)
    (imported : Import) (wire : Word) (keysAt valuesAt count : BitVec 32)
    (entries : Entries) (updated : MemoryState)
    (selected : operation imported = some (.unpackToMemory sparse))
    (found : mapEntries table wire = .ok entries)
    (written : unpackToMemory table memory entries keysAt.toNat valuesAt.toNat count.toNat sparse =
      .ok (updated, next)) :
    invoke imported #[.i64 wire, .i64 (Value.fromU32 keysAt), .i64 (Value.fromU32 valuesAt),
      .i64 (Value.fromU32 count)] memory table =
      { result := .ok (some (.i64 Value.fromVoid)), memory := some updated, state := next } := by
  simp [invoke, selected, execute, found, written, Bind.bind, Except.bind, Pure.pure, Except.pure]

end SorobanLean.Host.GuestMap
