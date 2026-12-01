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

private theorem key_lt_transitive (a b c : VectorEntry)
    (first : compareKey a b = .ok .lt) (second : compareKey b c = .ok .lt) :
    compareKey a c = .ok .lt := by
  simp only [compareKey, Except.ok.injEq] at first second ⊢
  exact ValueOrder.compareValues_lt_trans a.value b.value c.value first second

private theorem key_reverse (a b : VectorEntry) (increasing : compareKey a b = .ok .lt) :
    compareKey b a = .ok .gt := by
  simp only [compareKey, Except.ok.injEq] at increasing ⊢
  rw [← ValueOrder.compareValues_swap, increasing]
  rfl

private theorem key_refl (a : VectorEntry) : compareKey a a = .ok .eq := by simp [compareKey]

theorem lookup_after_put {entries next : Entries} {key value : VectorEntry}
    (updated : MapModel.put compareKey entries key value = .ok next) :
    MapModel.get compareKey next key = .ok value :=
  MapModel.get_put_same key_lt_transitive key_refl key_reverse updated

/-- SDK maps are ordered by guest values, independently of object handles. -/
abbrev Ordered (entries : MapModel.Entries VectorEntry ν) :=
  entries.Pairwise (MapModel.KeyLt compareKey)

private theorem compare_equal_values {a b : VectorEntry} (equal : compareKey a b = .ok .eq) :
    a.value = b.value :=
  (ValueOrder.compareValues_eq_iff _ _).mp (Except.ok.inj equal)

private theorem search_total (rows : Array (VectorEntry × ν)) (key : VectorEntry)
    (base size : Nat) (bound : base + size ≤ rows.size) :
    ∃ choice, VectorModel.binarySearchRange (fun row => compareKey row.1 key)
      rows base size bound = .ok choice := by
  rw [VectorModel.binarySearchRange]
  split
  · simp only [compareKey, Bind.bind, Except.bind]
    split
    · exact search_total rows key (base + size / 2 + 1) (size - (size / 2 + 1)) (by omega)
    · exact ⟨_, rfl⟩
    · exact search_total rows key base (size / 2) (by omega)
  · exact ⟨_, rfl⟩
termination_by size
decreasing_by all_goals omega

private theorem find_total (rows : MapModel.Entries VectorEntry ν) (key : VectorEntry) :
    ∃ choice, MapModel.find compareKey rows key = .ok choice := by
  obtain ⟨choice, found⟩ := search_total rows.toArray key 0 rows.length (by simp)
  exact ⟨choice, by simp [MapModel.find, found, Except.mapError]⟩

private theorem lookup_record {rows : MapModel.Entries VectorEntry ν} {key : VectorEntry}
    (ordered : Ordered rows) (row : VectorEntry × ν) (member : row ∈ rows) (same : row.1.value = key.value) :
    MapModel.get compareKey rows key = .ok row.2 := by
  obtain ⟨index, valid, atIndex⟩ := List.mem_iff_getElem.mp member
  have found := MapModel.get_by_ordered_pos ordered valid key_refl key_reverse
  rw [atIndex] at found
  simpa only [MapModel.get, MapModel.find, compareKey, same] using found

private theorem retained_lookup {before after : MapModel.Entries VectorEntry ν} {query : VectorEntry}
    (ordered : Ordered before) (orderedAfter : Ordered after)
    (retained : ∀ row : VectorEntry × ν, row.1.value = query.value → (row ∈ before ↔ row ∈ after)) :
    MapModel.get compareKey after query = MapModel.get compareKey before query := by
  obtain ⟨choice, found⟩ := find_total before query
  cases choice with
  | found index =>
    obtain ⟨valid, compared⟩ := MapModel.find_equal_key found
    obtain ⟨_, read⟩ := MapModel.get_found found
    have same := compare_equal_values compared
    exact (lookup_record orderedAfter _ ((retained _ same).mp (List.getElem_mem valid)) same).trans read.symm
  | missing index =>
    rw [MapModel.get_missing found]
    obtain ⟨choice, later⟩ := find_total after query
    cases choice with
    | missing index => exact MapModel.get_missing later
    | found index =>
      obtain ⟨valid, compared⟩ := MapModel.find_equal_key later
      have same := compare_equal_values compared
      have foundBefore := lookup_record ordered _ ((retained _ same).mpr (List.getElem_mem valid)) same
      rw [MapModel.get_missing found] at foundBefore
      contradiction

private theorem split_at_index {rows : List α} {i : Nat} (valid : i < rows.length) :
    rows.take i ++ rows[i] :: rows.drop (i + 1) = rows := by
  have drop := List.drop_eq_getElem?_toList_append (l := rows) (i := i)
  rw [getElem?_pos rows i valid] at drop
  simp only [Option.toList_some, List.singleton_append] at drop
  exact (congrArg (rows.take i ++ ·) drop.symm).trans (List.take_append_drop i rows)

/-- Writing an SDK map key preserves reads of every distinct guest value. -/
theorem lookup_after_put_other {before after : MapModel.Entries VectorEntry ν}
    {key query : VectorEntry} {value : ν} (ordered : Ordered before)
    (different : key.value ≠ query.value) (ran : MapModel.put compareKey before key value = .ok after) :
    Ordered after ∧ MapModel.get compareKey after query = MapModel.get compareKey before query := by
  have orderedAfter := MapModel.adjacent_sorted_pairwise key_lt_transitive _ (MapModel.put_preserves_order ran).2.1
  refine ⟨orderedAfter, retained_lookup ordered orderedAfter ?_⟩
  intro row matchQuery
  have newDifferent : row ≠ (key, value) := fun equal =>
    different (congrArg (fun (item : VectorEntry × ν) => item.1.value) equal ▸ matchQuery)
  obtain ⟨choice, found⟩ := find_total before key
  cases choice with
  | missing index =>
    obtain ⟨_, written, _, _⟩ := MapModel.put_inserts found ran
    calc
      row ∈ before ↔ row ∈ before.take index ++ before.drop index := by rw [List.take_append_drop]
      _ ↔ row ∈ after := by simp only [written, List.mem_append, List.mem_cons, newDifferent, false_or]
  | found index =>
    obtain ⟨valid, compared⟩ := MapModel.find_equal_key found
    obtain ⟨_, written, _⟩ := MapModel.put_replaces found ran
    rw [List.set_eq_take_append_cons_drop, ite_eq_left valid] at written
    have oldDifferent : row ≠ before[index] := fun equal =>
      different ((compare_equal_values compared).symm.trans
        ((congrArg (fun (item : VectorEntry × ν) => item.1.value) equal).symm.trans matchQuery))
    calc
      row ∈ before ↔ row ∈ before.take index ++ before[index] :: before.drop (index + 1) := by
        rw [split_at_index valid]
      _ ↔ row ∈ after := by simp only [written, List.mem_append, List.mem_cons, newDifferent, oldDifferent, false_or]

/-- Deleting an SDK map key preserves reads of every distinct guest value. -/
theorem lookup_after_del_other {before after : MapModel.Entries VectorEntry ν} {key query : VectorEntry}
    (ordered : Ordered before) (different : key.value ≠ query.value)
    (ran : MapModel.del compareKey before key = .ok after) :
    Ordered after ∧ MapModel.get compareKey after query = MapModel.get compareKey before query := by
  obtain ⟨choice, found⟩ := find_total before key
  cases choice with
  | missing index => rw [MapModel.del_missing found] at ran; contradiction
  | found index =>
    obtain ⟨valid, compared⟩ := MapModel.find_equal_key found
    obtain ⟨_, removed, _, sorted⟩ := MapModel.del_removes found ran
    have orderedAfter := MapModel.adjacent_sorted_pairwise key_lt_transitive _ sorted
    refine ⟨orderedAfter, retained_lookup ordered orderedAfter ?_⟩
    intro row matchQuery
    have oldDifferent : row ≠ before[index] := fun equal =>
      different ((compare_equal_values compared).symm.trans
        ((congrArg (fun (item : VectorEntry × ν) => item.1.value) equal).symm.trans matchQuery))
    calc
      row ∈ before ↔ row ∈ before.take index ++ before[index] :: before.drop (index + 1) := by
        rw [split_at_index valid]
      _ ↔ row ∈ after := by simp only [removed, List.eraseIdx_eq_take_drop_succ, List.mem_append, List.mem_cons, oldDifferent, false_or]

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

private theorem match_exact_queries (memory : MemoryState) (keysAt : Nat) (sparse : Bool)
    (keys : List ByteArray) (values : List VectorEntry) (index : Nat) (previous : Option ByteArray)
    (length : values.length = keys.length)
    (scanned : SymbolCodec.scanSlices (SymbolCodec.readSliceDescriptor memory keysAt) index keys.length =
      .ok keys)
    (ordered : keys.Pairwise (fun a b => compare a b = .lt))
    (previousOrdered : ∀ p, previous = some p → ∀ k ∈ keys, compare p k = .lt) :
    matchQueries memory keysAt sparse keys.length index previous
      ((keys.map fun key => (⟨.symbol key, none⟩ : VectorEntry)).zip values) = .ok values := by
  induction keys generalizing values index previous with
  | nil =>
    have empty : values = [] := List.length_eq_zero_iff.mp length
    simp [empty, matchQueries, Bind.bind, Except.bind, Pure.pure, Except.pure]
  | cons key rest ih =>
    cases values with
    | nil => simp at length
    | cons value tail =>
      have head := SymbolCodec.scan_slices_at (SymbolCodec.readSliceDescriptor memory keysAt)
        scanned (show (key :: rest)[0]? = some key by rfl)
      simp only [Nat.add_zero] at head
      have scannedTail : SymbolCodec.scanSlices (SymbolCodec.readSliceDescriptor memory keysAt)
          (index + 1) rest.length = .ok rest := by
        cases outcome : SymbolCodec.scanSlices (SymbolCodec.readSliceDescriptor memory keysAt)
            (index + 1) rest.length with
        | error reason =>
          simp [SymbolCodec.scanSlices, head, outcome, Bind.bind, Except.bind] at scanned
        | ok next =>
          simp [SymbolCodec.scanSlices, head, outcome, Bind.bind, Except.bind, Pure.pure, Except.pure] at scanned
          exact congrArg Except.ok scanned
      obtain ⟨headOrder, tailOrder⟩ := List.pairwise_cons.mp ordered
      have done := ih tail (index + 1) (some key) (by simpa using length) scannedTail
        tailOrder (fun p h => by cases h; exact headOrder)
      have matchHead :
          matchKey sparse key ((⟨.symbol key, none⟩, value) ::
            ((rest.map fun item => (⟨.symbol item, none⟩ : VectorEntry)).zip tail)) =
          .ok (value, ((rest.map fun item => (⟨.symbol item, none⟩ : VectorEntry)).zip tail)) := by
        simp [matchKey, symbolBytes, Bind.bind, Except.bind, Pure.pure, Except.pure]
      cases previous with
      | none =>
        simp [matchQueries, head, matchHead, done, Bind.bind, Except.bind, Pure.pure, Except.pure]
      | some p =>
        have ascending := previousOrdered p rfl key (by simp)
        simp [matchQueries, head, ascending, matchHead, done, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- A descriptor list that exactly names the ordered map keys writes all of
its values in order. This applies to either the dense or sparse import. -/
theorem unpack_exact_symbol_fields (table next : Table) (memory : MemoryState)
    (keys : List ByteArray) (values : List VectorEntry) (keysAt valuesAt : Nat)
    (sparse : Bool) (length : values.length = keys.length)
    (scanned : SymbolCodec.scanSlices (SymbolCodec.readSliceDescriptor memory keysAt) 0 keys.length = .ok keys)
    (ordered : keys.Pairwise (fun a b => compare a b = .lt))
    (writable : GuestValueMemory.checkRange (some memory) valuesAt keys.length = .ok memory)
    (wires : List Word) (marshalled : GuestVector.marshalEntries table values = .ok (wires, next)) :
    unpackToMemory table (some memory)
      ((keys.map fun key => (⟨.symbol key, none⟩ : VectorEntry)).zip values) keysAt valuesAt keys.length sparse =
      .ok (GuestValueMemory.writeWords memory valuesAt wires, next) := by
  have matched := match_exact_queries memory keysAt sparse keys values 0 none length scanned ordered
    (by simp)
  simp [unpackToMemory, length, matched, writable, marshalled, Bind.bind, Except.bind, Pure.pure, Except.pure]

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

/-!
Import-pinned map replies. Each theorem names `m/*`. Hypotheses are the decoded
map, key, and index; metering stays outside.
-/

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

private theorem map_ok (table : Table) (memory : Option MemoryState) (entries : Entries)
    (capacity : table.size < 2^31) :
    returnMap table memory (.ok entries) =
      .ok (GuestObjects.reference table.size 76, table.push (.map entries), memory) := by
  simp [returnMap, allocate, GuestObjects.alloc, GuestObjects.Object.tag, capacity,
    Except.mapError, Except.map, Bind.bind, Except.bind]

private theorem map_error (table : Table) (memory : Option MemoryState) (err : MapModel.Error Trap) :
    returnMap table memory (.error err) = .error (GuestObjects.mapError err) := by
  simp [returnMap, Except.mapError, Bind.bind, Except.bind]

private theorem value_ok (table next : Table) (memory : Option MemoryState)
    (entry : VectorEntry) (wire : Word)
    (returned : GuestVector.returnEntry table entry = .ok (wire, next)) :
    returnValue table memory (.ok entry) = .ok (wire, next, memory) := by
  simp [returnValue, returned, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem value_error (table : Table) (memory : Option MemoryState)
    (err : MapModel.Error Trap) :
    returnValue table memory (.error err) = .error (GuestObjects.mapError err) := by
  simp [returnValue, Except.mapError, Bind.bind, Except.bind]

private theorem vector_ok (table : Table) (memory : Option MemoryState)
    (entries : List VectorEntry) (capacity : table.size < 2^31) :
    allocate table memory (.vector entries) =
      .ok (GuestObjects.reference table.size 75, table.push (.vector entries), memory) := by
  simp [allocate, GuestObjects.alloc, GuestObjects.Object.tag, capacity, Except.map]

theorem new_vm (table : Table) (memory : Option MemoryState) (capacity : table.size < 2^31) :
    invoke ⟨"m", "_", 0⟩ #[] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 76)))
        memory
        state := table.push (.map (MapModel.new : Entries)) } := by
  refine invoke_ok ⟨"m", "_", 0⟩ .new table memory _ _ _ _ rfl ?_
  simp [execute, allocate, GuestObjects.alloc, GuestObjects.Object.tag, capacity, Except.map]

theorem put_vm (table : Table) (memory : Option MemoryState)
    (handle keyWire valueWire : Word) (entries result : Entries)
    (key value : VectorEntry) (decoded : mapEntries table handle = .ok entries)
    (decodedKey : GuestVector.readEntry table keyWire = .ok key)
    (decodedValue : GuestVector.readEntry table valueWire = .ok value)
    (model : MapModel.put compareKey entries key value = .ok result)
    (capacity : table.size < 2^31) :
    invoke ⟨"m", "0", 0⟩ #[.i64 handle, .i64 keyWire, .i64 valueWire] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 76)))
        memory
        state := table.push (.map result) } := by
  refine invoke_ok ⟨"m", "0", 0⟩ .put table memory _ _ _ _ rfl ?_
  simp [execute, decoded, decodedKey, decodedValue, model, map_ok table memory result capacity,
    Bind.bind, Except.bind]

theorem put_bad_handle (table : Table) (memory : Option MemoryState)
    (handle keyWire valueWire : Word) (trap : Trap)
    (decoded : mapEntries table handle = .error trap) :
    invoke ⟨"m", "0", 0⟩ #[.i64 handle, .i64 keyWire, .i64 valueWire] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"m", "0", 0⟩ .put table memory _ trap rfl ?_
  simp [execute, decoded, Bind.bind, Except.bind]

theorem put_bad_key (table : Table) (memory : Option MemoryState)
    (handle keyWire valueWire : Word) (entries : Entries) (trap : Trap)
    (decoded : mapEntries table handle = .ok entries)
    (bad : GuestVector.readEntry table keyWire = .error trap) :
    invoke ⟨"m", "0", 0⟩ #[.i64 handle, .i64 keyWire, .i64 valueWire] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"m", "0", 0⟩ .put table memory _ trap rfl ?_
  simp [execute, decoded, bad, Bind.bind, Except.bind]

theorem put_rejected (table : Table) (memory : Option MemoryState)
    (handle keyWire valueWire : Word) (entries : Entries) (key value : VectorEntry)
    (err : MapModel.Error Trap) (decoded : mapEntries table handle = .ok entries)
    (decodedKey : GuestVector.readEntry table keyWire = .ok key)
    (decodedValue : GuestVector.readEntry table valueWire = .ok value)
    (model : MapModel.put compareKey entries key value = .error err) :
    invoke ⟨"m", "0", 0⟩ #[.i64 handle, .i64 keyWire, .i64 valueWire] memory table =
      { result := .error (GuestObjects.mapError err), memory, state := table } := by
  refine invoke_trap ⟨"m", "0", 0⟩ .put table memory _ _ rfl ?_
  simp [execute, decoded, decodedKey, decodedValue, model, map_error, Bind.bind, Except.bind]

theorem get_vm (table next : Table) (memory : Option MemoryState)
    (handle keyWire : Word) (entries : Entries) (key entry : VectorEntry) (wire : Word)
    (decoded : mapEntries table handle = .ok entries)
    (decodedKey : GuestVector.readEntry table keyWire = .ok key)
    (got : MapModel.get compareKey entries key = .ok entry)
    (returned : GuestVector.returnEntry table entry = .ok (wire, next)) :
    invoke ⟨"m", "1", 0⟩ #[.i64 handle, .i64 keyWire] memory table =
      { result := .ok (some (.i64 wire)), memory, state := next } := by
  refine invoke_ok ⟨"m", "1", 0⟩ .get table memory _ _ _ _ rfl ?_
  simp [execute, decoded, decodedKey, got,
    value_ok table next memory entry wire returned, Bind.bind, Except.bind]

theorem get_bad_handle (table : Table) (memory : Option MemoryState)
    (handle keyWire : Word) (trap : Trap) (decoded : mapEntries table handle = .error trap) :
    invoke ⟨"m", "1", 0⟩ #[.i64 handle, .i64 keyWire] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"m", "1", 0⟩ .get table memory _ trap rfl ?_
  simp [execute, decoded, Bind.bind, Except.bind]

theorem get_bad_key (table : Table) (memory : Option MemoryState)
    (handle keyWire : Word) (entries : Entries) (trap : Trap)
    (decoded : mapEntries table handle = .ok entries)
    (bad : GuestVector.readEntry table keyWire = .error trap) :
    invoke ⟨"m", "1", 0⟩ #[.i64 handle, .i64 keyWire] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"m", "1", 0⟩ .get table memory _ trap rfl ?_
  simp [execute, decoded, bad, Bind.bind, Except.bind]

theorem get_rejected (table : Table) (memory : Option MemoryState)
    (handle keyWire : Word) (entries : Entries) (key : VectorEntry) (err : MapModel.Error Trap)
    (decoded : mapEntries table handle = .ok entries)
    (decodedKey : GuestVector.readEntry table keyWire = .ok key)
    (got : MapModel.get compareKey entries key = .error err) :
    invoke ⟨"m", "1", 0⟩ #[.i64 handle, .i64 keyWire] memory table =
      { result := .error (GuestObjects.mapError err), memory, state := table } := by
  refine invoke_trap ⟨"m", "1", 0⟩ .get table memory _ _ rfl ?_
  simp [execute, decoded, decodedKey, got, value_error, Bind.bind, Except.bind]

theorem del_vm (table : Table) (memory : Option MemoryState)
    (handle keyWire : Word) (entries result : Entries) (key : VectorEntry)
    (decoded : mapEntries table handle = .ok entries)
    (decodedKey : GuestVector.readEntry table keyWire = .ok key)
    (model : MapModel.del compareKey entries key = .ok result)
    (capacity : table.size < 2^31) :
    invoke ⟨"m", "2", 0⟩ #[.i64 handle, .i64 keyWire] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 76)))
        memory
        state := table.push (.map result) } := by
  refine invoke_ok ⟨"m", "2", 0⟩ .del table memory _ _ _ _ rfl ?_
  simp [execute, decoded, decodedKey, model, map_ok table memory result capacity,
    Bind.bind, Except.bind]

theorem del_bad_handle (table : Table) (memory : Option MemoryState)
    (handle keyWire : Word) (trap : Trap) (decoded : mapEntries table handle = .error trap) :
    invoke ⟨"m", "2", 0⟩ #[.i64 handle, .i64 keyWire] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"m", "2", 0⟩ .del table memory _ trap rfl ?_
  simp [execute, decoded, Bind.bind, Except.bind]

theorem del_bad_key (table : Table) (memory : Option MemoryState)
    (handle keyWire : Word) (entries : Entries) (trap : Trap)
    (decoded : mapEntries table handle = .ok entries)
    (bad : GuestVector.readEntry table keyWire = .error trap) :
    invoke ⟨"m", "2", 0⟩ #[.i64 handle, .i64 keyWire] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"m", "2", 0⟩ .del table memory _ trap rfl ?_
  simp [execute, decoded, bad, Bind.bind, Except.bind]

theorem del_rejected (table : Table) (memory : Option MemoryState)
    (handle keyWire : Word) (entries : Entries) (key : VectorEntry) (err : MapModel.Error Trap)
    (decoded : mapEntries table handle = .ok entries)
    (decodedKey : GuestVector.readEntry table keyWire = .ok key)
    (model : MapModel.del compareKey entries key = .error err) :
    invoke ⟨"m", "2", 0⟩ #[.i64 handle, .i64 keyWire] memory table =
      { result := .error (GuestObjects.mapError err), memory, state := table } := by
  refine invoke_trap ⟨"m", "2", 0⟩ .del table memory _ _ rfl ?_
  simp [execute, decoded, decodedKey, model, map_error, Bind.bind, Except.bind]

theorem len_vm (table : Table) (memory : Option MemoryState)
    (handle : Word) (entries : Entries) (count : Nat)
    (decoded : mapEntries table handle = .ok entries)
    (measured : MapModel.len (ε := Trap) entries = .ok count) :
    invoke ⟨"m", "3", 0⟩ #[.i64 handle] memory table =
      { result := .ok (some (.i64 (Value.fromU32 (BitVec.ofNat 32 count))))
        memory, state := table } := by
  refine invoke_ok ⟨"m", "3", 0⟩ .len table memory _ _ _ _ rfl ?_
  simp only [execute, decoded, Bind.bind, Except.bind]
  rw [measured]
  simp [Except.mapError, Pure.pure, Except.pure]

theorem len_bad_handle (table : Table) (memory : Option MemoryState)
    (handle : Word) (trap : Trap) (decoded : mapEntries table handle = .error trap) :
    invoke ⟨"m", "3", 0⟩ #[.i64 handle] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"m", "3", 0⟩ .len table memory _ trap rfl ?_
  simp [execute, decoded, Bind.bind, Except.bind]

theorem len_rejected (table : Table) (memory : Option MemoryState)
    (handle : Word) (entries : Entries) (err : MapModel.Error Trap)
    (decoded : mapEntries table handle = .ok entries)
    (measured : MapModel.len (ε := Trap) entries = .error err) :
    invoke ⟨"m", "3", 0⟩ #[.i64 handle] memory table =
      { result := .error (GuestObjects.mapError err), memory, state := table } := by
  refine invoke_trap ⟨"m", "3", 0⟩ .len table memory _ _ rfl ?_
  simp only [execute, decoded, Bind.bind, Except.bind]
  rw [measured]
  simp [Except.mapError]

theorem has_vm (table : Table) (memory : Option MemoryState)
    (handle keyWire : Word) (entries : Entries) (key : VectorEntry) (present : Bool)
    (decoded : mapEntries table handle = .ok entries)
    (decodedKey : GuestVector.readEntry table keyWire = .ok key)
    (checked : MapModel.has compareKey entries key = .ok present) :
    invoke ⟨"m", "4", 0⟩ #[.i64 handle, .i64 keyWire] memory table =
      { result := .ok (some (.i64 (Value.fromBool present))), memory, state := table } := by
  refine invoke_ok ⟨"m", "4", 0⟩ .has table memory _ _ _ _ rfl ?_
  simp [execute, decoded, decodedKey, checked, Except.mapError, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

theorem has_bad_handle (table : Table) (memory : Option MemoryState)
    (handle keyWire : Word) (trap : Trap) (decoded : mapEntries table handle = .error trap) :
    invoke ⟨"m", "4", 0⟩ #[.i64 handle, .i64 keyWire] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"m", "4", 0⟩ .has table memory _ trap rfl ?_
  simp [execute, decoded, Bind.bind, Except.bind]

theorem has_bad_key (table : Table) (memory : Option MemoryState)
    (handle keyWire : Word) (entries : Entries) (trap : Trap)
    (decoded : mapEntries table handle = .ok entries)
    (bad : GuestVector.readEntry table keyWire = .error trap) :
    invoke ⟨"m", "4", 0⟩ #[.i64 handle, .i64 keyWire] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"m", "4", 0⟩ .has table memory _ trap rfl ?_
  simp [execute, decoded, bad, Bind.bind, Except.bind]

theorem has_rejected (table : Table) (memory : Option MemoryState)
    (handle keyWire : Word) (entries : Entries) (key : VectorEntry) (err : MapModel.Error Trap)
    (decoded : mapEntries table handle = .ok entries)
    (decodedKey : GuestVector.readEntry table keyWire = .ok key)
    (checked : MapModel.has compareKey entries key = .error err) :
    invoke ⟨"m", "4", 0⟩ #[.i64 handle, .i64 keyWire] memory table =
      { result := .error (GuestObjects.mapError err), memory, state := table } := by
  refine invoke_trap ⟨"m", "4", 0⟩ .has table memory _ _ rfl ?_
  simp [execute, decoded, decodedKey, checked, Except.mapError, Bind.bind, Except.bind]

theorem key_by_pos_vm (table next : Table) (memory : Option MemoryState)
    (handle : Word) (index : BitVec 32) (entries : Entries) (entry : VectorEntry) (wire : Word)
    (decoded : mapEntries table handle = .ok entries)
    (got : MapModel.keyByPos (ε := Trap) entries index.toNat = .ok entry)
    (returned : GuestVector.returnEntry table entry = .ok (wire, next)) :
    invoke ⟨"m", "5", 0⟩ #[.i64 handle, .i64 (Value.fromU32 index)] memory table =
      { result := .ok (some (.i64 wire)), memory, state := next } := by
  refine invoke_ok ⟨"m", "5", 0⟩ .keyByPos table memory _ _ _ _ rfl ?_
  simp only [execute, decoded, read_index_from_u32, Bind.bind, Except.bind]
  rw [got]
  exact value_ok table next memory entry wire returned

theorem key_by_pos_bad_handle (table : Table) (memory : Option MemoryState)
    (handle : Word) (index : BitVec 32) (trap : Trap)
    (decoded : mapEntries table handle = .error trap) :
    invoke ⟨"m", "5", 0⟩ #[.i64 handle, .i64 (Value.fromU32 index)] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"m", "5", 0⟩ .keyByPos table memory _ trap rfl ?_
  simp [execute, decoded, Bind.bind, Except.bind]

theorem key_by_pos_bad_index (table : Table) (memory : Option MemoryState)
    (handle indexWire : Word) (entries : Entries) (trap : Trap)
    (decoded : mapEntries table handle = .ok entries)
    (bad : GuestStorage.decodeU32 indexWire = .error trap) :
    invoke ⟨"m", "5", 0⟩ #[.i64 handle, .i64 indexWire] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"m", "5", 0⟩ .keyByPos table memory _ trap rfl ?_
  simp [execute, decoded, bad, readIndex, Except.map, Bind.bind, Except.bind]

theorem key_by_pos_rejected (table : Table) (memory : Option MemoryState)
    (handle : Word) (index : BitVec 32) (entries : Entries) (err : MapModel.Error Trap)
    (decoded : mapEntries table handle = .ok entries)
    (got : MapModel.keyByPos (ε := Trap) entries index.toNat = .error err) :
    invoke ⟨"m", "5", 0⟩ #[.i64 handle, .i64 (Value.fromU32 index)] memory table =
      { result := .error (GuestObjects.mapError err), memory, state := table } := by
  refine invoke_trap ⟨"m", "5", 0⟩ .keyByPos table memory _ _ rfl ?_
  simp only [execute, decoded, read_index_from_u32, Bind.bind, Except.bind]
  rw [got]
  exact value_error table memory err

theorem val_by_pos_vm (table next : Table) (memory : Option MemoryState)
    (handle : Word) (index : BitVec 32) (entries : Entries) (entry : VectorEntry) (wire : Word)
    (decoded : mapEntries table handle = .ok entries)
    (got : MapModel.valByPos (ε := Trap) entries index.toNat = .ok entry)
    (returned : GuestVector.returnEntry table entry = .ok (wire, next)) :
    invoke ⟨"m", "6", 0⟩ #[.i64 handle, .i64 (Value.fromU32 index)] memory table =
      { result := .ok (some (.i64 wire)), memory, state := next } := by
  refine invoke_ok ⟨"m", "6", 0⟩ .valByPos table memory _ _ _ _ rfl ?_
  simp only [execute, decoded, read_index_from_u32, Bind.bind, Except.bind]
  rw [got]
  exact value_ok table next memory entry wire returned

theorem val_by_pos_bad_handle (table : Table) (memory : Option MemoryState)
    (handle : Word) (index : BitVec 32) (trap : Trap)
    (decoded : mapEntries table handle = .error trap) :
    invoke ⟨"m", "6", 0⟩ #[.i64 handle, .i64 (Value.fromU32 index)] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"m", "6", 0⟩ .valByPos table memory _ trap rfl ?_
  simp [execute, decoded, Bind.bind, Except.bind]

theorem val_by_pos_bad_index (table : Table) (memory : Option MemoryState)
    (handle indexWire : Word) (entries : Entries) (trap : Trap)
    (decoded : mapEntries table handle = .ok entries)
    (bad : GuestStorage.decodeU32 indexWire = .error trap) :
    invoke ⟨"m", "6", 0⟩ #[.i64 handle, .i64 indexWire] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"m", "6", 0⟩ .valByPos table memory _ trap rfl ?_
  simp [execute, decoded, bad, readIndex, Except.map, Bind.bind, Except.bind]

theorem val_by_pos_rejected (table : Table) (memory : Option MemoryState)
    (handle : Word) (index : BitVec 32) (entries : Entries) (err : MapModel.Error Trap)
    (decoded : mapEntries table handle = .ok entries)
    (got : MapModel.valByPos (ε := Trap) entries index.toNat = .error err) :
    invoke ⟨"m", "6", 0⟩ #[.i64 handle, .i64 (Value.fromU32 index)] memory table =
      { result := .error (GuestObjects.mapError err), memory, state := table } := by
  refine invoke_trap ⟨"m", "6", 0⟩ .valByPos table memory _ _ rfl ?_
  simp only [execute, decoded, read_index_from_u32, Bind.bind, Except.bind]
  rw [got]
  exact value_error table memory err

theorem keys_vm (table : Table) (memory : Option MemoryState)
    (handle : Word) (entries : Entries) (decoded : mapEntries table handle = .ok entries)
    (capacity : table.size < 2^31) :
    invoke ⟨"m", "7", 0⟩ #[.i64 handle] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 75)))
        memory
        state := table.push (.vector (MapModel.keys entries)) } := by
  refine invoke_ok ⟨"m", "7", 0⟩ .keys table memory _ _ _ _ rfl ?_
  simp [execute, decoded, vector_ok table memory (MapModel.keys entries) capacity,
    Bind.bind, Except.bind]

theorem keys_bad_handle (table : Table) (memory : Option MemoryState)
    (handle : Word) (trap : Trap) (decoded : mapEntries table handle = .error trap) :
    invoke ⟨"m", "7", 0⟩ #[.i64 handle] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"m", "7", 0⟩ .keys table memory _ trap rfl ?_
  simp [execute, decoded, Bind.bind, Except.bind]

theorem values_vm (table : Table) (memory : Option MemoryState)
    (handle : Word) (entries : Entries) (decoded : mapEntries table handle = .ok entries)
    (capacity : table.size < 2^31) :
    invoke ⟨"m", "8", 0⟩ #[.i64 handle] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 75)))
        memory
        state := table.push (.vector (MapModel.values entries)) } := by
  refine invoke_ok ⟨"m", "8", 0⟩ .values table memory _ _ _ _ rfl ?_
  simp [execute, decoded, vector_ok table memory (MapModel.values entries) capacity,
    Bind.bind, Except.bind]

theorem values_bad_handle (table : Table) (memory : Option MemoryState)
    (handle : Word) (trap : Trap) (decoded : mapEntries table handle = .error trap) :
    invoke ⟨"m", "8", 0⟩ #[.i64 handle] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"m", "8", 0⟩ .values table memory _ trap rfl ?_
  simp [execute, decoded, Bind.bind, Except.bind]

theorem new_from_memory_vm (table : Table) (memory : Option MemoryState)
    (keysAt valuesAt count : BitVec 32) (entries : Entries)
    (read : fromMemory table memory keysAt.toNat valuesAt.toNat count.toNat false = .ok entries)
    (capacity : table.size < 2^31) :
    invoke ⟨"m", "9", 0⟩ #[.i64 (Value.fromU32 keysAt), .i64 (Value.fromU32 valuesAt),
      .i64 (Value.fromU32 count)] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 76)))
        memory
        state := table.push (.map entries) } :=
  new_from_memory_wire table memory false ⟨"m", "9", 0⟩ keysAt valuesAt count entries rfl read capacity

theorem new_from_memory_error (table : Table) (memory : Option MemoryState)
    (keysAt valuesAt count : BitVec 32) (trap : Trap)
    (read : fromMemory table memory keysAt.toNat valuesAt.toNat count.toNat false = .error trap) :
    invoke ⟨"m", "9", 0⟩ #[.i64 (Value.fromU32 keysAt), .i64 (Value.fromU32 valuesAt),
      .i64 (Value.fromU32 count)] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"m", "9", 0⟩ (.newFromMemory false) table memory _ trap rfl ?_
  simp [execute, read, Bind.bind, Except.bind]

theorem unpack_vm (table next : Table) (memory : Option MemoryState)
    (wire : Word) (keysAt valuesAt count : BitVec 32) (entries : Entries) (updated : MemoryState)
    (found : mapEntries table wire = .ok entries)
    (written : unpackToMemory table memory entries keysAt.toNat valuesAt.toNat count.toNat false =
      .ok (updated, next)) :
    invoke ⟨"m", "a", 0⟩ #[.i64 wire, .i64 (Value.fromU32 keysAt), .i64 (Value.fromU32 valuesAt),
      .i64 (Value.fromU32 count)] memory table =
      { result := .ok (some (.i64 Value.fromVoid)), memory := some updated, state := next } :=
  unpack_to_memory_wire table next memory false ⟨"m", "a", 0⟩ wire keysAt valuesAt count entries
    updated rfl found written

theorem unpack_bad_handle (table : Table) (memory : Option MemoryState)
    (wire : Word) (keysAt valuesAt count : BitVec 32) (trap : Trap)
    (decoded : mapEntries table wire = .error trap) :
    invoke ⟨"m", "a", 0⟩ #[.i64 wire, .i64 (Value.fromU32 keysAt), .i64 (Value.fromU32 valuesAt),
      .i64 (Value.fromU32 count)] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"m", "a", 0⟩ (.unpackToMemory false) table memory _ trap rfl ?_
  simp [execute, decoded, Bind.bind, Except.bind]

theorem unpack_error (table : Table) (memory : Option MemoryState)
    (wire : Word) (keysAt valuesAt count : BitVec 32) (entries : Entries) (trap : Trap)
    (found : mapEntries table wire = .ok entries)
    (written : unpackToMemory table memory entries keysAt.toNat valuesAt.toNat count.toNat false =
      .error trap) :
    invoke ⟨"m", "a", 0⟩ #[.i64 wire, .i64 (Value.fromU32 keysAt), .i64 (Value.fromU32 valuesAt),
      .i64 (Value.fromU32 count)] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"m", "a", 0⟩ (.unpackToMemory false) table memory _ trap rfl ?_
  simp [execute, found, written, Bind.bind, Except.bind]

theorem new_from_memory_sparse_vm (table : Table) (memory : Option MemoryState)
    (keysAt valuesAt count : BitVec 32) (entries : Entries)
    (read : fromMemory table memory keysAt.toNat valuesAt.toNat count.toNat true = .ok entries)
    (capacity : table.size < 2^31) :
    invoke ⟨"m", "b", 0⟩ #[.i64 (Value.fromU32 keysAt), .i64 (Value.fromU32 valuesAt),
      .i64 (Value.fromU32 count)] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 76)))
        memory
        state := table.push (.map entries) } :=
  new_from_memory_wire table memory true ⟨"m", "b", 0⟩ keysAt valuesAt count entries rfl read capacity

theorem new_from_memory_sparse_error (table : Table) (memory : Option MemoryState)
    (keysAt valuesAt count : BitVec 32) (trap : Trap)
    (read : fromMemory table memory keysAt.toNat valuesAt.toNat count.toNat true = .error trap) :
    invoke ⟨"m", "b", 0⟩ #[.i64 (Value.fromU32 keysAt), .i64 (Value.fromU32 valuesAt),
      .i64 (Value.fromU32 count)] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"m", "b", 0⟩ (.newFromMemory true) table memory _ trap rfl ?_
  simp [execute, read, Bind.bind, Except.bind]

theorem unpack_sparse_vm (table next : Table) (memory : Option MemoryState)
    (wire : Word) (keysAt valuesAt count : BitVec 32) (entries : Entries) (updated : MemoryState)
    (found : mapEntries table wire = .ok entries)
    (written : unpackToMemory table memory entries keysAt.toNat valuesAt.toNat count.toNat true =
      .ok (updated, next)) :
    invoke ⟨"m", "c", 0⟩ #[.i64 wire, .i64 (Value.fromU32 keysAt), .i64 (Value.fromU32 valuesAt),
      .i64 (Value.fromU32 count)] memory table =
      { result := .ok (some (.i64 Value.fromVoid)), memory := some updated, state := next } :=
  unpack_to_memory_wire table next memory true ⟨"m", "c", 0⟩ wire keysAt valuesAt count entries
    updated rfl found written

theorem unpack_sparse_bad_handle (table : Table) (memory : Option MemoryState)
    (wire : Word) (keysAt valuesAt count : BitVec 32) (trap : Trap)
    (decoded : mapEntries table wire = .error trap) :
    invoke ⟨"m", "c", 0⟩ #[.i64 wire, .i64 (Value.fromU32 keysAt), .i64 (Value.fromU32 valuesAt),
      .i64 (Value.fromU32 count)] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"m", "c", 0⟩ (.unpackToMemory true) table memory _ trap rfl ?_
  simp [execute, decoded, Bind.bind, Except.bind]

theorem unpack_sparse_error (table : Table) (memory : Option MemoryState)
    (wire : Word) (keysAt valuesAt count : BitVec 32) (entries : Entries) (trap : Trap)
    (found : mapEntries table wire = .ok entries)
    (written : unpackToMemory table memory entries keysAt.toNat valuesAt.toNat count.toNat true =
      .error trap) :
    invoke ⟨"m", "c", 0⟩ #[.i64 wire, .i64 (Value.fromU32 keysAt), .i64 (Value.fromU32 valuesAt),
      .i64 (Value.fromU32 count)] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"m", "c", 0⟩ (.unpackToMemory true) table memory _ trap rfl ?_
  simp [execute, found, written, Bind.bind, Except.bind]

end SorobanLean.Host.GuestMap
