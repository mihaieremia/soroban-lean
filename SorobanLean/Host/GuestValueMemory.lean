import SorobanLean.Host.BytesMemory
import SorobanLean.Host.Value

namespace SorobanLean.Host.GuestValueMemory

open SorobanLean.Wasm

abbrev Word := Value.Word

/-- Validate a sequence of eight-byte guest Vals in the same order as the host. -/
def checkRange (memory : Option MemoryState) (start count : Nat) : Except Trap MemoryState :=
  if 2^32 ≤ start + 8 * count then .error BytesMemory.objectRangeOverflow
  else match memory with
    | none => .error BytesMemory.memoryMissing
    | some available =>
      if available.bytes.size < start + 8 * count then .error BytesMemory.memoryIndexBounds
      else .ok available

def readWords (memory : Option MemoryState) (start count : Nat) : Except Trap (List Word) := do
  let available ← checkRange memory start count
  return (List.range count).map fun index =>
    BitVec.ofNat 64 (Memory.assembleLE (Memory.readBytes available.bytes (start + 8 * index) 8))

def encodeWords (words : List Word) : List Memory.Byte :=
  words.flatMap fun word => Memory.disassembleLE word.toNat 8

/-- Write after validating the complete range and translating the outgoing Vals. -/
def writeWords (memory : MemoryState) (start : Nat) (words : List Word) : MemoryState :=
  { memory with bytes := Memory.writeBytes memory.bytes start (encodeWords words) }

@[simp] theorem encode_words_length (words : List Word) :
    (encodeWords words).length = 8 * words.length := by
  induction words with
  | nil => rfl
  | cons word rest ih =>
    change (Memory.disassembleLE word.toNat 8 ++ encodeWords rest).length = _
    rw [List.length_append, Memory.disassembleLE_length, ih, List.length_cons, Nat.mul_succ]
    omega

theorem range_overflow (memory : Option MemoryState) (start count : Nat)
    (outside : 2^32 ≤ start + 8 * count) :
    checkRange memory start count = .error BytesMemory.objectRangeOverflow := by
  simp [checkRange, outside]

theorem range_missing (start count : Nat) (fits : start + 8 * count < 2^32) :
    checkRange none start count = .error BytesMemory.memoryMissing := by
  simp [checkRange, Nat.not_le_of_lt fits]

theorem range_out_of_bounds (memory : MemoryState) (start count : Nat)
    (fits : start + 8 * count < 2^32) (outside : memory.bytes.size < start + 8 * count) :
    checkRange (some memory) start count = .error BytesMemory.memoryIndexBounds := by
  simp [checkRange, Nat.not_le_of_lt fits, outside]

theorem read_words_length (memory : Option MemoryState) (start count : Nat) (words : List Word)
    (read : readWords memory start count = .ok words) : words.length = count := by
  unfold readWords at read
  cases result : checkRange memory start count <;>
    simp [result, Bind.bind, Except.bind, Pure.pure, Except.pure] at read
  rw [← read]
  simp

theorem write_words_size (memory : MemoryState) (start : Nat) (words : List Word) :
    (writeWords memory start words).bytes.size = memory.bytes.size := by
  simp [writeWords]

theorem write_words_snapshot (memory : MemoryState) (start : Nat) (words : List Word)
    (fits : start + 8 * words.length ≤ memory.bytes.size) :
    Memory.readBytes (writeWords memory start words).bytes start (8 * words.length) =
      encodeWords words := by
  rw [← encode_words_length words]
  exact Memory.readBytes_writeBytes memory.bytes (encodeWords words) (start := start)
    (by simpa using fits)

/-- A successful Val range check provides both the u32 endpoint and the
visible memory bound. -/
theorem checked_range_bounds (memory : MemoryState) (start count : Nat)
    (checked : checkRange (some memory) start count = .ok memory) :
    start + 8 * count < 2^32 ∧ start + 8 * count ≤ memory.bytes.size := by
  by_cases fits : start + 8 * count < 2^32
  · by_cases within : start + 8 * count ≤ memory.bytes.size
    · exact ⟨fits, within⟩
    · rw [range_out_of_bounds _ _ _ fits (Nat.lt_of_not_ge within)] at checked
      contradiction
  · rw [range_overflow _ _ _ (Nat.le_of_not_gt fits)] at checked
    contradiction

private theorem encoded_word_at (words : List (BitVec 64)) (index byte : Nat) (wire : BitVec 64)
    (selected : words[index]? = some wire) (inside : byte < 8) :
    (encodeWords words)[8 * index + byte]? =
      (Memory.disassembleLE wire.toNat 8)[byte]? := by
  induction words generalizing index with
  | nil => simp at selected
  | cons before following ih =>
    cases index with
    | zero =>
      simp at selected
      subst wire
      simp only [Nat.mul_zero, Nat.zero_add, encodeWords, List.flatMap_cons]
      rw [List.getElem?_append_left (by simpa using inside)]
    | succ index =>
      simp only [List.getElem?_cons_succ] at selected
      simp only [encodeWords, List.flatMap_cons]
      have beforeBytes : (Memory.disassembleLE before.toNat 8).length = 8 := by simp
      rw [List.getElem?_append_right (by rw [beforeBytes]; omega), beforeBytes,
        show 8 * (index + 1) + byte - 8 = 8 * index + byte by omega]
      exact ih index selected

/-- Reading an aligned field after an in-range Val write returns the exact
word supplied to the Host write. -/
theorem load_written_word (memory : MemoryState) (destination : BitVec 32)
    (words : List (BitVec 64)) (index : Nat) (offset : BitVec 32) (wire : BitVec 64)
    (selected : words[index]? = some wire) (aligned : offset.toNat = 8 * index)
    (range : destination.toNat + 8 * words.length ≤ memory.bytes.size) :
    Memory.loadU 64 8 (writeWords memory destination.toNat words).bytes
      destination offset = .ok wire := by
  let start := destination.toNat
  let written := writeWords memory start words
  let packed := encodeWords words
  have fits : index < words.length :=
    List.getElem?_eq_some_iff.mp selected |>.1
  have whole : start + packed.length ≤ memory.bytes.size := by simpa [packed, start] using range
  have inside : start + 8 * index + 8 ≤ written.bytes.size := by
    rw [write_words_size]
    omega
  have bytes : Memory.readBytes written.bytes (start + 8 * index) 8 =
      Memory.disassembleLE wire.toNat 8 := by
    apply List.ext_getElem?
    intro byte
    by_cases valid : byte < 8
    · rw [Memory.readBytes_get inside valid]
      change (Memory.writeBytes memory.bytes start packed)[start + 8 * index + byte]? = _
      rw [show start + 8 * index + byte = start + (8 * index + byte) by omega]
      have bound : 8 * index + byte < packed.length := by simp [packed]; omega
      rw [Memory.writeBytes_inside _ _ whole bound]
      exact encoded_word_at words index byte wire selected valid
    · rw [List.getElem?_eq_none (by rw [Memory.readBytes_length inside]; omega),
        List.getElem?_eq_none (by simp; omega)]
  have assembled : Memory.assembleLE (Memory.readBytes written.bytes (start + 8 * index) 8) = wire.toNat := by
    rw [bytes, Memory.assemble_disassemble]
    apply Nat.mod_eq_of_lt
    exact wire.isLt
  simp only [Memory.loadU, Memory.load, Memory.effectiveAddress, aligned]
  change Except.map (BitVec.setWidth 64) (if start + 8 * index + 8 ≤ written.bytes.size then
      Except.ok (BitVec.ofNat 64 (Memory.assembleLE (Memory.readBytes written.bytes (start + 8 * index) 8)))
    else Except.error Memory.Trap.outOfBounds) = _
  rw [ite_eq_left inside, assembled]
  simp [Except.map]

end SorobanLean.Host.GuestValueMemory
