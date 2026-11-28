import SorobanLean.Wasm.Syntax

namespace SorobanLean.Host.BytesMemory

open SorobanLean.Wasm

/-!
Byte-buffer transfers through Protocol 30's linear-memory ABI. Positions and
counts have already been decoded from U32 values. The optional memory is the
guest's exported `memory`. Object lookup, allocation, and metering are supplied
by the host dispatcher.
-/

def objectRangeOverflow : Trap := .hostError 8 0
def objectIndexBounds : Trap := .hostError 4 1
def memoryMissing : Trap := .hostError 1 3
def memoryIndexBounds : Trap := .hostError 1 1

def snapshot (memory : MemoryState) (pos count : Nat) : ByteArray :=
  ⟨((Memory.readBytes memory.bytes pos count).map UInt8.ofBitVec).toArray⟩

def objectSlice (bytes : ByteArray) (pos count : Nat) : List Memory.Byte :=
  ((bytes.data.extract pos (pos + count)).toList).map UInt8.toBitVec

/-- Replacing a range may extend the immutable object and fill a gap with zeros. -/
def replace (bytes : ByteArray) (pos : Nat) (slice : ByteArray) : ByteArray :=
  ⟨bytes.data.extract 0 pos ++ Array.replicate (pos - bytes.size) 0 ++
    slice.data ++ bytes.data.extract (pos + slice.size) bytes.size⟩

def newFromLinearMemory (memory : Option MemoryState) (pos count : Nat) :
    Except Trap ByteArray :=
  match memory with
  | none => .error memoryMissing
  | some mem =>
    if pos + count ≤ mem.bytes.size then .ok (snapshot mem pos count)
    else .error memoryIndexBounds

def copyToLinearMemory (memory : Option MemoryState) (bytes : ByteArray)
    (bufferPos memoryPos count : Nat) : Except Trap MemoryState :=
  if 2 ^ 32 ≤ bufferPos + count then .error objectRangeOverflow
  else if bytes.size < bufferPos + count then .error objectIndexBounds
  else match memory with
    | none => .error memoryMissing
    | some mem =>
      if memoryPos + count ≤ mem.bytes.size then
        .ok { mem with bytes := Memory.writeBytes mem.bytes memoryPos (objectSlice bytes bufferPos count) }
      else .error memoryIndexBounds

def copyFromLinearMemory (memory : Option MemoryState) (bytes : ByteArray)
    (bufferPos memoryPos count : Nat) : Except Trap ByteArray :=
  if 2 ^ 32 ≤ bufferPos + count then .error objectRangeOverflow
  else (newFromLinearMemory memory memoryPos count).map (replace bytes bufferPos)

theorem snapshot_size {mem : MemoryState} {pos count : Nat}
    (bounds : pos + count ≤ mem.bytes.size) :
    (snapshot mem pos count).size = count := by
  simpa [snapshot, ByteArray.size] using Memory.readBytes_length bounds

theorem snapshot_byte {mem : MemoryState} {pos count i : Nat}
    (bounds : pos + count ≤ mem.bytes.size) (inside : i < count) :
    (snapshot mem pos count).data[i]? = mem.bytes[pos + i]?.map UInt8.ofBitVec := by
  simp only [snapshot, List.getElem?_toArray, List.getElem?_map]
  rw [Memory.readBytes_get bounds inside]

theorem objectSlice_size {bytes : ByteArray} {pos count : Nat}
    (bounds : pos + count ≤ bytes.size) :
    (objectSlice bytes pos count).length = count := by
  simpa [objectSlice, Memory.readBytes] using
    (Memory.readBytes_length (memory := bytes.data.map UInt8.toBitVec) (by simpa using bounds))

theorem objectSlice_byte {bytes : ByteArray} {pos count i : Nat}
    (bounds : pos + count ≤ bytes.size) (inside : i < count) :
    (objectSlice bytes pos count)[i]? = bytes.data[pos + i]?.map UInt8.toBitVec := by
  simp only [objectSlice, List.getElem?_map, Array.getElem?_toList]
  have dataBounds : pos + count ≤ bytes.data.size := bounds
  rw [Array.getElem?_extract, Nat.min_eq_left dataBounds, Nat.add_sub_cancel_left,
    ite_eq_left inside]

theorem replace_size (bytes : ByteArray) (pos : Nat) (slice : ByteArray) :
    (replace bytes pos slice).size = max bytes.size (pos + slice.size) := by
  simp only [replace, ByteArray.size, Array.size_append, Array.size_extract, Array.size_replicate,
    Nat.sub_zero, Nat.min_self]
  omega

theorem replace_prefix (bytes slice : ByteArray) {pos i : Nat}
    (inside : i < pos) (stored : i < bytes.size) :
    (replace bytes pos slice).data[i]? = bytes.data[i]? := by
  have leftRange : i < (bytes.data.extract 0 pos).size := by
    simp [Array.size_extract]
    omega
  have prefixPadded :
      i < (bytes.data.extract 0 pos ++ Array.replicate (pos - bytes.size) (0 : UInt8)).size := by
    simp
    omega
  have prefixSlice :
      i < (bytes.data.extract 0 pos ++ Array.replicate (pos - bytes.size) (0 : UInt8) ++
        slice.data).size := by
    simp
    omega
  rw [replace]
  simp only [Array.getElem?_append_left prefixSlice, Array.getElem?_append_left prefixPadded,
    Array.getElem?_append_left leftRange, Array.getElem?_extract]
  have leftIndex : i < min pos bytes.data.size - 0 := by
    simpa only [Array.size_extract] using leftRange
  rw [ite_eq_left leftIndex, Nat.zero_add]

private theorem padded_prefix_size (bytes : ByteArray) (pos : Nat) :
    (bytes.data.extract 0 pos ++ Array.replicate (pos - bytes.size) (0 : UInt8)).size = pos := by
  simp only [Array.size_append, Array.size_extract, Array.size_replicate, Nat.sub_zero,
    ByteArray.size_data]
  omega

private theorem padded_and_slice_size (bytes slice : ByteArray) (pos : Nat) :
    (bytes.data.extract 0 pos ++ Array.replicate (pos - bytes.size) (0 : UInt8) ++ slice.data).size =
      pos + slice.size := by
  rw [Array.size_append, padded_prefix_size, ByteArray.size_data]

theorem replace_slice_byte (bytes slice : ByteArray) {pos i : Nat} (inside : i < slice.size) :
    (replace bytes pos slice).data[pos + i]? = slice.data[i]? := by
  have inPaddedAndSlice :
      pos + i < (bytes.data.extract 0 pos ++ Array.replicate (pos - bytes.size) (0 : UInt8) ++
        slice.data).size := by
    rw [padded_and_slice_size]
    omega
  have afterPadded :
      (bytes.data.extract 0 pos ++ Array.replicate (pos - bytes.size) (0 : UInt8)).size ≤ pos + i := by
    simp only [padded_prefix_size]
    omega
  simp only [replace, Array.getElem?_append_left inPaddedAndSlice,
    Array.getElem?_append_right afterPadded, padded_prefix_size, Nat.add_sub_cancel_left]

theorem replace_gap (bytes slice : ByteArray) {pos i : Nat} (afterObject : bytes.size ≤ i)
    (beforeSlice : i < pos) :
    (replace bytes pos slice).data[i]? = some 0 := by
  have prefixSize : (bytes.data.extract 0 pos).size = bytes.size := by
    simp [Array.size_extract, Nat.min_eq_right (by omega : bytes.size ≤ pos)]
  have afterPrefix : (bytes.data.extract 0 pos).size ≤ i := by simpa [prefixSize] using afterObject
  have inPadded : i < (bytes.data.extract 0 pos ++ Array.replicate (pos - bytes.size) (0 : UInt8)).size := by
    rw [padded_prefix_size]
    exact beforeSlice
  have inPaddedAndSlice :
      i < (bytes.data.extract 0 pos ++ Array.replicate (pos - bytes.size) (0 : UInt8) ++ slice.data).size := by
    rw [padded_and_slice_size]
    omega
  simp only [replace, Array.getElem?_append_left inPaddedAndSlice, Array.getElem?_append_left inPadded,
    Array.getElem?_append_right afterPrefix, Array.getElem?_replicate, prefixSize,
    ite_eq_left (show i - bytes.size < pos - bytes.size by omega)]

theorem replace_suffix (bytes slice : ByteArray) {pos i : Nat} (afterSlice : pos + slice.size ≤ i) :
    (replace bytes pos slice).data[i]? = bytes.data[i]? := by
  have afterPaddedAndSlice :
      (bytes.data.extract 0 pos ++ Array.replicate (pos - bytes.size) (0 : UInt8) ++ slice.data).size ≤ i := by
    simpa only [padded_and_slice_size] using afterSlice
  simp only [replace, Array.getElem?_append_right afterPaddedAndSlice,
    padded_and_slice_size, Array.getElem?_extract, ByteArray.size_data, Nat.min_self]
  rw [show pos + slice.size + (i - (pos + slice.size)) = i by omega]
  by_cases inside : i < bytes.size
  · rw [ite_eq_left (show i - (pos + slice.size) < bytes.size - (pos + slice.size) by omega)]
  · rw [ite_eq_right (show ¬ i - (pos + slice.size) < bytes.size - (pos + slice.size) by omega)]
    exact (Array.getElem?_eq_none (by simpa using Nat.le_of_not_gt inside)).symm

theorem new_from_linear_memory_spec (memory : Option MemoryState) (pos count : Nat) :
    newFromLinearMemory memory pos count =
      match memory with
      | none => .error memoryMissing
      | some mem =>
        if pos + count ≤ mem.bytes.size then .ok (snapshot mem pos count)
        else .error memoryIndexBounds := rfl

theorem new_from_linear_memory_ok {mem : MemoryState} {pos count : Nat}
    (bounds : pos + count ≤ mem.bytes.size) :
    newFromLinearMemory (some mem) pos count = .ok (snapshot mem pos count) := by
  simp [newFromLinearMemory, bounds]

theorem new_from_linear_memory_snapshot {mem : MemoryState} {pos count : Nat}
    (bounds : pos + count ≤ mem.bytes.size) :
    let result := snapshot mem pos count
    newFromLinearMemory (some mem) pos count = .ok result ∧ result.size = count ∧
      ∀ i, i < count → result.data[i]? = mem.bytes[pos + i]?.map UInt8.ofBitVec := by
  exact ⟨new_from_linear_memory_ok bounds, snapshot_size bounds, fun _ => snapshot_byte bounds⟩

theorem copy_to_linear_memory_object_error (memory : Option MemoryState) (bytes : ByteArray)
    (bufferPos memoryPos count : Nat) :
    (2 ^ 32 ≤ bufferPos + count →
      copyToLinearMemory memory bytes bufferPos memoryPos count = .error objectRangeOverflow) ∧
    (bufferPos + count < 2 ^ 32 → bytes.size < bufferPos + count →
      copyToLinearMemory memory bytes bufferPos memoryPos count = .error objectIndexBounds) := by
  constructor
  · intro overflow
    simp [copyToLinearMemory, overflow]
  · intro fits outOfBounds
    simp [copyToLinearMemory, Nat.not_le_of_gt fits, outOfBounds]

theorem copy_to_linear_memory_memory_error (bytes : ByteArray) {bufferPos memoryPos count : Nat}
    (fits : bufferPos + count < 2 ^ 32) (bounds : bufferPos + count ≤ bytes.size) :
    copyToLinearMemory none bytes bufferPos memoryPos count = .error memoryMissing ∧
    ∀ mem : MemoryState, mem.bytes.size < memoryPos + count →
      copyToLinearMemory (some mem) bytes bufferPos memoryPos count = .error memoryIndexBounds := by
  constructor
  · simp [copyToLinearMemory, Nat.not_le_of_gt fits, Nat.not_lt_of_ge bounds]
  · intro mem outOfBounds
    simp [copyToLinearMemory, Nat.not_le_of_gt fits, Nat.not_lt_of_ge bounds,
      Nat.not_le_of_gt outOfBounds]

theorem copy_to_linear_memory_ok (mem : MemoryState) (bytes : ByteArray)
    {bufferPos memoryPos count : Nat} (fits : bufferPos + count < 2 ^ 32)
    (objectBounds : bufferPos + count ≤ bytes.size) (memoryBounds : memoryPos + count ≤ mem.bytes.size) :
    let updated := { mem with bytes := Memory.writeBytes mem.bytes memoryPos (objectSlice bytes bufferPos count) }
    copyToLinearMemory (some mem) bytes bufferPos memoryPos count = .ok updated ∧
      updated.bytes.size = mem.bytes.size ∧ updated.maxPages = mem.maxPages ∧
      (∀ i, i < count → updated.bytes[memoryPos + i]? = bytes.data[bufferPos + i]?.map UInt8.toBitVec) ∧
      (∀ i, i < memoryPos ∨ memoryPos + count ≤ i → updated.bytes[i]? = mem.bytes[i]?) := by
  have length := objectSlice_size objectBounds
  refine ⟨by simp [copyToLinearMemory, Nat.not_le_of_gt fits, Nat.not_lt_of_ge objectBounds,
    memoryBounds], by simp, rfl, ?_, ?_⟩
  · intro i inside
    rw [Memory.writeBytes_inside mem.bytes _ (by simpa only [length] using memoryBounds)
      (by simpa only [length] using inside)]
    exact objectSlice_byte objectBounds inside
  · intro i outside
    exact Memory.writeBytes_outside mem.bytes _ (by simpa only [length] using outside)

theorem copy_from_linear_memory_object_error (memory : Option MemoryState) (bytes : ByteArray)
    (bufferPos memoryPos count : Nat) (overflow : 2 ^ 32 ≤ bufferPos + count) :
    copyFromLinearMemory memory bytes bufferPos memoryPos count = .error objectRangeOverflow := by
  simp [copyFromLinearMemory, overflow]

theorem copy_from_linear_memory_memory_error (memory : Option MemoryState) (bytes : ByteArray)
    {bufferPos memoryPos count : Nat} (fits : bufferPos + count < 2 ^ 32) {error : Trap}
    (failed : newFromLinearMemory memory memoryPos count = .error error) :
    copyFromLinearMemory memory bytes bufferPos memoryPos count = .error error := by
  simp [copyFromLinearMemory, Nat.not_le_of_gt fits, failed, Except.map]

theorem copy_from_linear_memory_ok (mem : MemoryState) (bytes : ByteArray)
    {bufferPos memoryPos count : Nat} (fits : bufferPos + count < 2 ^ 32)
    (bounds : memoryPos + count ≤ mem.bytes.size) :
    let updated := replace bytes bufferPos (snapshot mem memoryPos count)
    copyFromLinearMemory (some mem) bytes bufferPos memoryPos count = .ok updated ∧
      updated.size = max bytes.size (bufferPos + count) := by
  refine ⟨?_, ?_⟩
  · simp [copyFromLinearMemory, Nat.not_le_of_gt fits, new_from_linear_memory_ok bounds, Except.map]
  · rw [replace_size, snapshot_size bounds]

theorem copy_from_linear_memory_snapshot (mem : MemoryState) (bytes result : ByteArray)
    {bufferPos memoryPos count : Nat} (fits : bufferPos + count < 2 ^ 32)
    (bounds : memoryPos + count ≤ mem.bytes.size)
    (succeeded : copyFromLinearMemory (some mem) bytes bufferPos memoryPos count = .ok result) :
    (∀ i, i < count → result.data[bufferPos + i]? = mem.bytes[memoryPos + i]?.map UInt8.ofBitVec) ∧
    (∀ i, i < bufferPos → i < bytes.size → result.data[i]? = bytes.data[i]?) ∧
    (∀ i, bytes.size ≤ i → i < bufferPos → result.data[i]? = some 0) ∧
    (∀ i, bufferPos + count ≤ i → result.data[i]? = bytes.data[i]?) := by
  have success := (copy_from_linear_memory_ok mem bytes fits bounds).1
  rw [succeeded] at success
  have result_eq := Except.ok.inj success
  subst result
  have length := snapshot_size bounds
  constructor
  · intro i index
    rw [replace_slice_byte _ _ (by simpa only [length] using index)]
    exact snapshot_byte bounds index
  exact ⟨fun _ => replace_prefix _ _, fun _ => replace_gap _ _,
    fun _ afterSlice => replace_suffix _ _ (by simpa only [length] using afterSlice)⟩

end SorobanLean.Host.BytesMemory
