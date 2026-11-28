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

end SorobanLean.Host.GuestValueMemory
