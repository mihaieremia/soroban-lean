import SorobanLean.Host.Bytes
import SorobanLean.Host.BytesMemory
import SorobanLean.Host.RuntimeVal

namespace SorobanLean.SDK

/-!
Decoded value semantics for the Soroban Rust SDK 29.0.1 byte-buffer API. Rust
slice inputs denote valid guest memory ranges, and byte objects are represented
by their contents. The models omit allocation, budget, and object-handle
failures. An outer `Except.error` represents failure of the SDK call. Optional
returns and the `BytesN` conversion result model ordinary Rust return values.
-/

namespace Bytes

inductive Error where
  | host (error : Host.Bytes.Error)
  | rangeBoundOverflow
  | copyLengthMismatch
  deriving DecidableEq, Repr

abbrev Result := Except Error

private def liftHost (result : Except Host.Bytes.Error α) : Result α :=
  result.mapError Error.host

abbrev new : ByteArray := Host.Bytes.new

abbrev from_slice : ByteArray → ByteArray := id

abbrev from_array := from_slice

/-- Soroban strings retain the raw bytes, including non-UTF-8 input. -/
def to_string (bytes : ByteArray) : Host.RuntimeVal := .string bytes

def len (bytes : ByteArray) : Result Nat := liftHost (Host.Bytes.len bytes)

def is_empty (bytes : ByteArray) : Result Bool := (len bytes).map (· == 0)

def set (bytes : ByteArray) (index : UInt32) (value : UInt8) : Result ByteArray :=
  liftHost (Host.Bytes.put bytes index.toNat value.toNat)

def get_unchecked (bytes : ByteArray) (index : UInt32) : Result UInt8 :=
  (liftHost (Host.Bytes.get bytes index.toNat)).map UInt8.ofNat

def get (bytes : ByteArray) (index : UInt32) : Result (Option UInt8) := do
  if index.toNat < (← len bytes) then (get_unchecked bytes index).map some
  else pure none

def first_unchecked (bytes : ByteArray) : Result UInt8 :=
  (liftHost (Host.Bytes.front bytes)).map UInt8.ofNat

def last_unchecked (bytes : ByteArray) : Result UInt8 :=
  (liftHost (Host.Bytes.back bytes)).map UInt8.ofNat

def first (bytes : ByteArray) : Result (Option UInt8) := do
  if ← is_empty bytes then pure none else (first_unchecked bytes).map some

def last (bytes : ByteArray) : Result (Option UInt8) := do
  if ← is_empty bytes then pure none else (last_unchecked bytes).map some

def remove_unchecked (bytes : ByteArray) (index : UInt32) : Result ByteArray :=
  liftHost (Host.Bytes.del bytes index.toNat)

def remove (bytes : ByteArray) (index : UInt32) : Result (Option Unit × ByteArray) := do
  if index.toNat < (← len bytes) then
    return (some (), ← remove_unchecked bytes index)
  else
    return (none, bytes)

def push_back (bytes : ByteArray) (value : UInt8) : Result ByteArray :=
  liftHost (Host.Bytes.push bytes value.toNat)

def pop_back_unchecked (bytes : ByteArray) : Result (UInt8 × ByteArray) := do
  let value ← last_unchecked bytes
  return (value, ← liftHost (Host.Bytes.pop bytes))

def pop_back (bytes : ByteArray) : Result (Option UInt8 × ByteArray) := do
  let some value ← last bytes | return (none, bytes)
  return (some value, ← liftHost (Host.Bytes.pop bytes))

def insert (bytes : ByteArray) (index : UInt32) (value : UInt8) : Result ByteArray :=
  liftHost (Host.Bytes.insert bytes index.toNat value.toNat)

def append (bytes suffix : ByteArray) : Result ByteArray :=
  liftHost (Host.Bytes.append bytes suffix)

inductive Bound where
  | included (index : UInt32)
  | excluded (index : UInt32)
  | unbounded
  deriving DecidableEq, Repr

private def checkedIncrement (index : UInt32) : Result Nat :=
  if index.toNat + 1 < 2 ^ 32 then .ok (index.toNat + 1) else .error .rangeBoundOverflow

def slice (bytes : ByteArray) (start stop : Bound) : Result ByteArray := do
  let first ← match start with
    | .included index => pure index.toNat
    | .excluded index => checkedIncrement index
    | .unbounded => pure 0
  let last ← match stop with
    | .included index => checkedIncrement index
    | .excluded index => pure index.toNat
    | .unbounded => len bytes
  liftHost (Host.Bytes.slice bytes first last)

def insert_from_bytes (bytes : ByteArray) (index : UInt32) (inserted : ByteArray) :
    Result ByteArray := do
  let before ← slice bytes .unbounded (.excluded index)
  let withInserted ← append before inserted
  append withInserted (← slice bytes (.included index) .unbounded)

def insert_from_slice (bytes : ByteArray) (index : UInt32) (inserted : ByteArray) :
    Result ByteArray :=
  insert_from_bytes bytes index (from_slice inserted)

abbrev insert_from_array := insert_from_slice

private def copyFrom (bytes : ByteArray) (position : Nat) (source : ByteArray) :
    Result ByteArray :=
  if position + source.size < 2 ^ 32 then .ok (Host.BytesMemory.replace bytes position source)
  else .error (.host .arithDomain)

def copy_from_slice (bytes : ByteArray) (position : UInt32) (source : ByteArray) :
    Result ByteArray :=
  copyFrom bytes position.toNat source

def extend_from_slice (bytes source : ByteArray) : Result ByteArray := do
  copyFrom bytes (← len bytes) source

abbrev extend_from_array := extend_from_slice

/-- The returned bytes represent the full replacement contents of the Rust slice. -/
def copy_into_slice (bytes : ByteArray) (destinationLength : Nat) : Result ByteArray := do
  if (← len bytes) = destinationLength then return bytes
  else .error .copyLengthMismatch

@[simp]
theorem len_of_valid (bytes : ByteArray) (fits : bytes.size < 2 ^ 32) :
    len bytes = .ok bytes.size := by
  simp [len, liftHost, Host.Bytes.len, fits, Except.mapError]

theorem len_spec (bytes : ByteArray) (length : Nat) :
    len bytes = .ok length ↔ bytes.size < 2 ^ 32 ∧ length = bytes.size := by
  rw [← Host.Bytes.len_spec bytes length]
  unfold len liftHost
  cases Host.Bytes.len bytes <;> simp [Except.mapError]

theorem get_unchecked_spec (bytes : ByteArray) (index : UInt32) :
    get_unchecked bytes index =
      match bytes.data[index.toNat]? with
      | some value => .ok value
      | none => .error (.host .indexBounds) := by
  unfold get_unchecked Host.Bytes.get liftHost
  cases bytes.data[index.toNat]? <;> simp [Except.map, Except.mapError]

theorem get_spec (bytes : ByteArray) (index : UInt32) (fits : bytes.size < 2 ^ 32) :
    get bytes index = .ok bytes.data[index.toNat]? := by
  rw [get, len_of_valid bytes fits]
  by_cases inside : index.toNat < bytes.size
  · simp [Bind.bind, Except.bind, inside, get_unchecked_spec, Except.map]
  · simp [Bind.bind, Except.bind, inside, Pure.pure, Except.pure]

theorem first_spec (bytes : ByteArray) (fits : bytes.size < 2 ^ 32) :
    first bytes = .ok bytes.data[0]? := by
  unfold first is_empty
  rw [len_of_valid bytes fits]
  by_cases empty : bytes.size = 0
  · simp [Except.map, Bind.bind, Except.bind, empty, Pure.pure, Except.pure]
  · have inside : 0 < bytes.size := by omega
    simp [Except.map, Bind.bind, Except.bind, empty, first_unchecked, liftHost,
      Host.Bytes.front_spec, inside, Except.mapError]

theorem last_spec (bytes : ByteArray) (fits : bytes.size < 2 ^ 32) :
    last bytes = .ok bytes.data[bytes.size - 1]? := by
  unfold last is_empty
  rw [len_of_valid bytes fits]
  by_cases empty : bytes.size = 0
  · simp [Except.map, Bind.bind, Except.bind, empty, Pure.pure, Except.pure]
  · have nonempty : 0 < bytes.size := by omega
    have inside : bytes.size - 1 < bytes.size := by omega
    simp [Except.map, Bind.bind, Except.bind, empty, last_unchecked, liftHost,
      Host.Bytes.back_spec, nonempty, Array.getElem?_eq_getElem (xs := bytes.data) inside,
      Except.mapError]

theorem set_spec {bytes result : ByteArray} {index : UInt32} {value : UInt8}
    (success : set bytes index value = .ok result) :
    index.toNat < bytes.size ∧ result.size = bytes.size ∧
      ∀ i, result.data[i]? = if i = index.toNat then some value else bytes.data[i]? := by
  have updated : Host.Bytes.put bytes index.toNat value.toNat = .ok result := by
    cases h : Host.Bytes.put bytes index.toNat value.toNat <;>
      simp [set, liftHost, Except.mapError, h] at success ⊢
    exact success
  obtain ⟨_, bound, size, contents⟩ := Host.Bytes.put_spec updated
  exact ⟨bound, size, by simpa using contents⟩

theorem set_out_of_bounds (bytes : ByteArray) (index : UInt32) (value : UInt8)
    (outside : bytes.size ≤ index.toNat) :
    set bytes index value = .error (.host .indexBounds) := by
  rw [set, Host.Bytes.put_out_of_bounds bytes _ _ value.toNat_lt outside]
  rfl

theorem remove_out_of_bounds (bytes : ByteArray) (index : UInt32)
    (fits : bytes.size < 2 ^ 32) (outside : bytes.size ≤ index.toNat) :
    remove bytes index = .ok (none, bytes) ∧
      remove_unchecked bytes index = .error (.host .indexBounds) := by
  simp [remove, len_of_valid bytes fits, Nat.not_lt_of_ge outside, Bind.bind, Except.bind,
    Pure.pure, Except.pure, remove_unchecked, liftHost, Except.mapError,
    Host.Bytes.del_out_of_bounds bytes _ outside]

theorem remove_in_bounds (bytes : ByteArray) (index : UInt32)
    (fits : bytes.size < 2 ^ 32) (inside : index.toNat < bytes.size) :
    remove bytes index = .ok (some (), ⟨bytes.data.eraseIdx index.toNat inside⟩) := by
  simp [remove, len_of_valid bytes fits, inside, remove_unchecked, Host.Bytes.del, liftHost,
    Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem pop_back_empty (bytes : ByteArray) (empty : bytes.size = 0) :
    pop_back bytes = .ok (none, bytes) ∧
      pop_back_unchecked bytes = .error (.host .indexBounds) := by
  have fits : bytes.size < 2 ^ 32 := by simp [empty]
  simp [pop_back, last_spec bytes fits, pop_back_unchecked, last_unchecked,
    Host.Bytes.back_spec, empty, liftHost, Except.mapError, Except.map, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

theorem pop_back_nonempty (bytes : ByteArray) (fits : bytes.size < 2 ^ 32)
    (nonempty : 0 < bytes.size) :
    ∃ value : UInt8,
      bytes.data[bytes.size - 1]? = some value ∧
      pop_back bytes = .ok (some value, ⟨bytes.data.pop⟩) ∧
      pop_back_unchecked bytes = .ok (value, ⟨bytes.data.pop⟩) := by
  have inside : bytes.size - 1 < bytes.size := by omega
  refine ⟨bytes.data[bytes.size - 1], Array.getElem?_eq_getElem (xs := bytes.data) inside, ?_⟩
  have notEmpty : bytes.size ≠ 0 := by omega
  simp [pop_back, last_spec bytes fits, Array.getElem?_eq_getElem (xs := bytes.data) inside,
    pop_back_unchecked, last_unchecked, Host.Bytes.back_spec, nonempty, Host.Bytes.pop, notEmpty,
    liftHost, Except.mapError, Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem slice_exclusive (bytes : ByteArray) (start stop : UInt32) :
    slice bytes (.included start) (.excluded stop) =
      (Host.Bytes.slice bytes start.toNat stop.toNat).mapError Error.host := rfl

theorem slice_overflow_stop (bytes : ByteArray) (index : UInt32)
    (overflow : 2 ^ 32 ≤ index.toNat + 1) :
    slice bytes .unbounded (.included index) = .error .rangeBoundOverflow := by
  simp [slice, checkedIncrement, Nat.not_lt_of_ge overflow, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

theorem insert_from_bytes_ok (bytes inserted : ByteArray) (index : UInt32)
    (inside : index.toNat ≤ bytes.size) (fits : bytes.size + inserted.size < 2 ^ 32) :
    insert_from_bytes bytes index inserted =
      .ok ⟨bytes.data.extract 0 index.toNat ++ inserted.data ++
        bytes.data.extract index.toNat bytes.size⟩ := by
  let before : ByteArray := ⟨bytes.data.extract 0 index.toNat⟩
  let after : ByteArray := ⟨bytes.data.extract index.toNat bytes.size⟩
  let combined : ByteArray := ⟨before.data ++ inserted.data⟩
  have sizeFits : bytes.size < 2 ^ 32 := by omega
  have beforeSize : before.size = index.toNat := by
    change (bytes.data.extract 0 index.toNat).size = index.toNat
    simp [Array.size_extract, Nat.min_eq_left inside]
  have afterSize : after.size = bytes.size - index.toNat := by
    change (bytes.data.extract index.toNat bytes.size).size = bytes.size - index.toNat
    simp [Array.size_extract]
  have combinedSize : combined.size = index.toNat + inserted.size := by
    change (before.data ++ inserted.data).size = index.toNat + inserted.size
    simp [Array.size_append, beforeSize]
  have firstSlice : slice bytes .unbounded (.excluded index) = .ok before := by
    simp [slice, liftHost, Host.Bytes.slice, inside, Except.mapError, Bind.bind, Except.bind,
      Pure.pure, Except.pure, before]
  have lastSlice : slice bytes (.included index) .unbounded = .ok after := by
    simp [slice, len_of_valid bytes sizeFits, liftHost, Host.Bytes.slice, inside, Except.mapError,
      Bind.bind, Except.bind, Pure.pure, Except.pure, after]
  have firstFits : before.size + inserted.size < 2 ^ 32 := by omega
  have lastFits : combined.size + after.size < 2 ^ 32 := by omega
  have firstAppend : append before inserted = .ok combined := by
    simp only [append, Host.Bytes.append, firstFits, ite_true, liftHost, Except.mapError, combined]
  have lastAppend : append combined after = .ok ⟨combined.data ++ after.data⟩ := by
    simp only [append, Host.Bytes.append, lastFits, ite_true, liftHost, Except.mapError]
  simp only [insert_from_bytes, firstSlice, lastSlice, firstAppend, lastAppend,
    Bind.bind, Except.bind, combined, before, after]

theorem insert_from_bytes_out_of_bounds (bytes inserted : ByteArray) (index : UInt32)
    (outside : bytes.size < index.toNat) :
    insert_from_bytes bytes index inserted = .error (.host .indexBounds) := by
  simp [insert_from_bytes, slice, liftHost, Host.Bytes.slice_out_of_bounds bytes 0 index.toNat
    (.inr outside), Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem from_slice_matches_memory (memory : Wasm.MemoryState) (position count : Nat)
    (inside : position + count ≤ memory.bytes.size) :
    Host.BytesMemory.newFromLinearMemory (some memory) position count =
      .ok (from_slice (Host.BytesMemory.snapshot memory position count)) :=
  Host.BytesMemory.new_from_linear_memory_ok inside

theorem copy_from_slice_ok (bytes source : ByteArray) (position : UInt32)
    (fits : position.toNat + source.size < 2 ^ 32) :
    let updated := Host.BytesMemory.replace bytes position.toNat source
    copy_from_slice bytes position source = .ok updated ∧
      updated.size = max bytes.size (position.toNat + source.size) ∧
      (∀ i, i < source.size → updated.data[position.toNat + i]? = source.data[i]?) ∧
      (∀ i, bytes.size ≤ i → i < position.toNat → updated.data[i]? = some 0) := by
  exact ⟨by simp [copy_from_slice, copyFrom, fits], Host.BytesMemory.replace_size _ _ _,
    fun _ => Host.BytesMemory.replace_slice_byte _ _,
    fun _ => Host.BytesMemory.replace_gap _ _⟩

theorem copy_from_slice_overflow (bytes source : ByteArray) (position : UInt32)
    (overflow : 2 ^ 32 ≤ position.toNat + source.size) :
    copy_from_slice bytes position source = .error (.host .arithDomain) := by
  simp [copy_from_slice, copyFrom, Nat.not_lt_of_ge overflow]

theorem copy_from_slice_matches_memory (memory : Wasm.MemoryState) (bytes : ByteArray)
    (position : UInt32) (start count : Nat) (inside : start + count ≤ memory.bytes.size)
    (fits : position.toNat + count < 2 ^ 32) :
    let source := Host.BytesMemory.snapshot memory start count
    let updated := Host.BytesMemory.replace bytes position.toNat source
    copy_from_slice bytes position source = .ok updated ∧
      Host.BytesMemory.copyFromLinearMemory (some memory) bytes position.toNat start count =
        .ok updated := by
  have size := Host.BytesMemory.snapshot_size inside
  have sourceFits : position.toNat + (Host.BytesMemory.snapshot memory start count).size < 2 ^ 32 :=
    size.symm ▸ fits
  exact ⟨(copy_from_slice_ok _ _ _ sourceFits).1,
    (Host.BytesMemory.copy_from_linear_memory_ok memory bytes fits inside).1⟩

theorem copy_into_slice_spec (bytes : ByteArray) (destinationLength : Nat)
    (fits : bytes.size < 2 ^ 32) :
    copy_into_slice bytes destinationLength =
      if bytes.size = destinationLength then .ok bytes else .error .copyLengthMismatch := by
  simp [copy_into_slice, len_of_valid bytes fits, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem copy_into_slice_matches_memory (memory : Wasm.MemoryState) (bytes : ByteArray)
    (position : Nat) (fits : bytes.size < 2 ^ 32) (inside : position + bytes.size ≤ memory.bytes.size) :
    ∃ updated, copy_into_slice bytes bytes.size = .ok bytes ∧
      Host.BytesMemory.copyToLinearMemory (some memory) bytes 0 position bytes.size = .ok updated ∧
      (∀ i, i < bytes.size → updated.bytes[position + i]? = bytes.data[i]?.map UInt8.toBitVec) ∧
      (∀ i, i < position ∨ position + bytes.size ≤ i → updated.bytes[i]? = memory.bytes[i]?) := by
  have copied := Host.BytesMemory.copy_to_linear_memory_ok memory bytes
    (bufferPos := 0) (by simpa only [Nat.zero_add] using fits) (by simp) inside
  refine ⟨_, ?_, copied.1, ?_, copied.2.2.2.2⟩
  · simp [copy_into_slice_spec bytes _ fits]
  · simpa only [Nat.zero_add] using copied.2.2.2.1

end Bytes

structure BytesN (n : Nat) where
  bytes : ByteArray
  size_eq : bytes.size = n
  size_fits : n < 2 ^ 32

namespace BytesN

inductive ConversionError where
  | lengthMismatch
  deriving DecidableEq, Repr

/-- The outer error represents a failing host length call. A length mismatch
is the ordinary SDK conversion error. -/
def try_from_bytes (n : Nat) (bytes : ByteArray) :
    Bytes.Result (Except ConversionError (BytesN n)) :=
  match h : Bytes.len bytes with
  | .error error => .error error
  | .ok size =>
    if correct : size = n then
      let facts := (Bytes.len_spec bytes size).mp h
      let size_eq := facts.2.symm.trans correct
      .ok (.ok ⟨bytes, size_eq, size_eq ▸ facts.1⟩)
    else .ok (.error .lengthMismatch)

def from_array (bytes : ByteArray) (size_eq : bytes.size = n) (size_fits : n < 2 ^ 32) :
    BytesN n :=
  ⟨Bytes.from_array bytes, size_eq, size_fits⟩

abbrev to_bytes (value : BytesN n) : ByteArray := value.bytes

abbrev to_array (value : BytesN n) : ByteArray := value.bytes

def len (_value : BytesN n) : Nat := n

def is_empty (_value : BytesN n) : Bool := n == 0

def get (value : BytesN n) (index : UInt32) : Bytes.Result (Option UInt8) :=
  Bytes.get value.bytes index

def get_unchecked (value : BytesN n) (index : UInt32) : Bytes.Result UInt8 :=
  Bytes.get_unchecked value.bytes index

def first (value : BytesN n) : Bytes.Result (Option UInt8) := Bytes.first value.bytes

def first_unchecked (value : BytesN n) : Bytes.Result UInt8 := Bytes.first_unchecked value.bytes

def last (value : BytesN n) : Bytes.Result (Option UInt8) := Bytes.last value.bytes

def last_unchecked (value : BytesN n) : Bytes.Result UInt8 := Bytes.last_unchecked value.bytes

def set (value : BytesN n) (index : UInt32) (byte : UInt8) : Bytes.Result (BytesN n) :=
  match h : Bytes.set value.bytes index byte with
  | .ok replaced => .ok ⟨replaced, (Bytes.set_spec h).2.1.trans value.size_eq, value.size_fits⟩
  | .error error => .error error

theorem try_from_bytes_roundtrip (value : BytesN n) :
    try_from_bytes n value.bytes = .ok (.ok value) := by
  cases value with
  | mk bytes size fits =>
    unfold try_from_bytes
    have success := Bytes.len_of_valid bytes (show bytes.size < 2 ^ 32 by simpa [size] using fits)
    split
    · rename_i error failed
      rw [success] at failed
      contradiction
    · rename_i length decoded
      rw [success] at decoded
      have length_eq := Except.ok.inj decoded
      subst length
      simp [size]

theorem try_from_bytes_mismatch (bytes : ByteArray) (n : Nat)
    (fits : bytes.size < 2 ^ 32) (mismatch : bytes.size ≠ n) :
    try_from_bytes n bytes = .ok (.error .lengthMismatch) := by
  unfold try_from_bytes
  have success := Bytes.len_of_valid bytes fits
  split
  · rename_i error failed
    rw [success] at failed
    contradiction
  · rename_i length decoded
    rw [success] at decoded
    have length_eq := Except.ok.inj decoded
    subst length
    simp [mismatch]

theorem get_spec (value : BytesN n) (index : UInt32) :
    get value index = .ok value.bytes.data[index.toNat]? :=
  Bytes.get_spec _ _ (by simpa only [value.size_eq] using value.size_fits)

theorem set_spec {value result : BytesN n} {index : UInt32} {byte : UInt8}
    (success : set value index byte = .ok result) :
    index.toNat < n ∧
      ∀ i, result.bytes.data[i]? = if i = index.toNat then some byte else value.bytes.data[i]? := by
  unfold set at success
  split at success
  · rename_i replaced updated
    cases success
    obtain ⟨inside, _, contents⟩ := Bytes.set_spec updated
    exact ⟨value.size_eq ▸ inside, contents⟩
  · contradiction

theorem set_out_of_bounds (value : BytesN n) (index : UInt32) (byte : UInt8)
    (outside : n ≤ index.toNat) :
    set value index byte = .error (.host .indexBounds) := by
  have bounds : value.bytes.size ≤ index.toNat := value.size_eq.symm ▸ outside
  unfold set
  split
  · rename_i replaced success
    rw [Bytes.set_out_of_bounds value.bytes index byte bounds] at success
    contradiction
  · rename_i error failed
    rw [Bytes.set_out_of_bounds value.bytes index byte bounds] at failed
    exact congrArg Except.error (Except.error.inj failed.symm)

end BytesN

end SorobanLean.SDK
