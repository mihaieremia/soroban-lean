import SorobanLean.Host.BytesMemory
import SorobanLean.Host.Value

namespace SorobanLean.Host.SymbolCodec

open SorobanLean.Wasm

abbrev Word := Value.Word

def smallTag : Value.Tag := 14

def objectTag : Value.Tag := 74

def maxSmallLength : Nat := 9

def maxObjectLength : Nat := 32

def invalidInput : Trap := .hostError 8 2

def missingValue : Trap := .hostError 8 3

/-- The pinned host admits exactly ASCII digits, letters, and underscores. -/
def byteCode (byte : UInt8) : Option Nat :=
  let n := byte.toNat
  if n = 95 then some 1
  else if 48 ≤ n ∧ n ≤ 57 then some (n - 46)
  else if 65 ≤ n ∧ n ≤ 90 then some (n - 53)
  else if 97 ≤ n ∧ n ≤ 122 then some (n - 59)
  else none

def decodeCode (code : Nat) : Option UInt8 :=
  if code = 1 then some 95
  else if 2 ≤ code ∧ code ≤ 11 then some (UInt8.ofNat (code + 46))
  else if 12 ≤ code ∧ code ≤ 37 then some (UInt8.ofNat (code + 53))
  else if 38 ≤ code ∧ code ≤ 63 then some (UInt8.ofNat (code + 59))
  else none

private def encodeCodes : List UInt8 → Option (List Nat)
  | [] => some []
  | byte :: rest => do
    let code ← byteCode byte
    let codes ← encodeCodes rest
    pure (code :: codes)

/-- The least significant character appears first in this list of digits. -/
private def packCodes : List Nat → Nat
  | [] => 0
  | code :: rest => code + 64 * packCodes rest

private def unpackCodes : Nat → Nat → List Nat
  | 0, _ => []
  | count + 1, body => body % 64 :: unpackCodes count (body / 64)

def encodeSmall (bytes : ByteArray) : Except Trap Word :=
  if bytes.size ≤ maxSmallLength then
    match encodeCodes bytes.data.toList with
    | some codes => .ok (Value.pack (BitVec.ofNat 56 (packCodes codes.reverse)) smallTag)
    | none => .error invalidInput
  else .error invalidInput

/-- The host checks the upper two bits of the body. Its iterator skips every
    zero code and emits nonzero codes from most to least significant. -/
def decodeSmall (word : Word) : Except Trap ByteArray :=
  let body := (Value.body word).toNat
  if Value.rawTag word = smallTag ∧ body < 2 ^ 54 then
    .ok ⟨((unpackCodes maxSmallLength body).reverse.filterMap decodeCode).toArray⟩
  else .error invalidInput

/-- The object constructor also accepts short names. The caller allocates the
    object even if those bytes have a small representation. -/
def validateObject (bytes : ByteArray) : Except Trap ByteArray :=
  if bytes.size ≤ maxObjectLength then
    match encodeCodes bytes.data.toList with
    | some _ => .ok bytes
    | none => .error invalidInput
  else .error invalidInput

inductive Representation where
  | small (word : Word)
  | object (bytes : ByteArray)

def encode (bytes : ByteArray) : Except Trap Representation :=
  if bytes.size ≤ maxSmallLength then (encodeSmall bytes).map .small
  else (validateObject bytes).map .object

/-- Generic Val comparison uses the decoded unsigned bytes for a Symbol, even
    when the inputs have different wire representations. -/
def compareBytes (lhs rhs : ByteArray) : Ordering := compare lhs rhs

abbrev copyToLinearMemory := BytesMemory.copyToLinearMemory

def newFromLinearMemory (memory : Option MemoryState) (position count : Nat) :
    Except Trap ByteArray :=
  (BytesMemory.newFromLinearMemory memory position count).bind validateObject

def symbolLen (bytes : ByteArray) : Nat := bytes.size

/-- Read one Wasm32 guest slice descriptor, a little-endian pointer/length pair.
    The pinned 64-bit host checks the descriptor location using usize and its
    payload endpoint using u32. The pointed-to bytes need no text validation. -/
def readSliceDescriptor (memory : MemoryState) (base index : Nat) : Except Trap ByteArray :=
  let descriptor := base + index * 8
  if 2 ^ 64 ≤ descriptor + 8 then .error BytesMemory.objectRangeOverflow
  else if memory.bytes.size < descriptor + 8 then .error BytesMemory.memoryIndexBounds
  else
    let pointer := Memory.assembleLE (Memory.readBytes memory.bytes descriptor 4)
    let length := Memory.assembleLE (Memory.readBytes memory.bytes (descriptor + 4) 4)
    if 2 ^ 32 ≤ pointer + length then .error BytesMemory.objectRangeOverflow
    else if memory.bytes.size < pointer + length then .error BytesMemory.memoryIndexBounds
    else .ok (BytesMemory.snapshot memory pointer length)

/-- Read the descriptors in ascending index order, applying the supplied
    validation or conversion before reading the next descriptor. -/
def scanSlices (read : Nat → Except Trap α) : Nat → Nat → Except Trap (List α)
  | _, 0 => .ok []
  | index, count + 1 => do
    let item ← read index
    let rest ← scanSlices read (index + 1) count
    pure (item :: rest)

def firstIndex (symbol : ByteArray) (slices : List ByteArray) : Option Nat :=
  slices.findIdx? (fun bytes => bytes == symbol)

def indexInLinearMemory (memory : Option MemoryState) (symbol : ByteArray) (base count : Nat) :
    Except Trap Nat := do
  let some available := memory | throw BytesMemory.memoryMissing
  let slices ← scanSlices (readSliceDescriptor available base) 0 count
  match firstIndex symbol slices with
  | none => .error missingValue
  | some index =>
    if index < 2 ^ 32 then .ok index else .error BytesMemory.objectRangeOverflow

theorem byte_code_repertoire (byte : UInt8) :
    (byteCode byte).isSome = true ↔
      byte.toNat = 95 ∨ (48 ≤ byte.toNat ∧ byte.toNat ≤ 57) ∨
      (65 ≤ byte.toNat ∧ byte.toNat ≤ 90) ∨ (97 ≤ byte.toNat ∧ byte.toNat ≤ 122) := by
  by_cases underscore : byte.toNat = 95
  · simp [byteCode, underscore]
  · by_cases digit : 48 ≤ byte.toNat ∧ byte.toNat ≤ 57
    · simp [byteCode, underscore, digit]
    · by_cases upper : 65 ≤ byte.toNat ∧ byte.toNat ≤ 90
      · simp [byteCode, underscore, digit, upper]
      · by_cases lower : 97 ≤ byte.toNat ∧ byte.toNat ≤ 122
        · simp [byteCode, underscore, digit, upper, lower]
        · simp [byteCode, underscore, digit, upper, lower]

private theorem of_sub_add (byte : UInt8) (offset : Nat) (fits : offset ≤ byte.toNat) :
    UInt8.ofNat (byte.toNat - offset + offset) = byte := by
  rw [Nat.sub_add_cancel fits, UInt8.ofNat_toNat]

theorem byte_code_info {byte : UInt8} {code : Nat} (encoded : byteCode byte = some code) :
    0 < code ∧ code < 64 ∧ decodeCode code = some byte := by
  dsimp only [byteCode] at encoded
  split at encoded
  next underscore =>
    cases encoded
    have equal : byte = 95 := UInt8.toNat_inj.mp (by simpa using underscore)
    simp [decodeCode, equal]
  next notUnderscore =>
    split at encoded
    next digit =>
      cases encoded
      have branch : 2 ≤ byte.toNat - 46 ∧ byte.toNat - 46 ≤ 11 := by omega
      have notOne : byte.toNat - 46 ≠ 1 := by omega
      refine ⟨by omega, by omega, ?_⟩
      simp only [decodeCode, ite_eq_right notOne, ite_eq_left branch, of_sub_add byte 46 (by omega)]
    next notDigit =>
      split at encoded
      next uppercase =>
        cases encoded
        have branch : 12 ≤ byte.toNat - 53 ∧ byte.toNat - 53 ≤ 37 := by omega
        have notOne : byte.toNat - 53 ≠ 1 := by omega
        have notFirst : ¬(2 ≤ byte.toNat - 53 ∧ byte.toNat - 53 ≤ 11) := by omega
        refine ⟨by omega, by omega, ?_⟩
        simp only [decodeCode, ite_eq_right notOne, ite_eq_right notFirst, ite_eq_left branch,
          of_sub_add byte 53 (by omega)]
      next notUppercase =>
        split at encoded
        next lowercase =>
          cases encoded
          have branch : 38 ≤ byte.toNat - 59 ∧ byte.toNat - 59 ≤ 63 := by omega
          have notOne : byte.toNat - 59 ≠ 1 := by omega
          have notFirst : ¬(2 ≤ byte.toNat - 59 ∧ byte.toNat - 59 ≤ 11) := by omega
          have notSecond : ¬(12 ≤ byte.toNat - 59 ∧ byte.toNat - 59 ≤ 37) := by omega
          refine ⟨by omega, by omega, ?_⟩
          simp only [decodeCode, ite_eq_right notOne, ite_eq_right notFirst, ite_eq_right notSecond, ite_eq_left branch,
            of_sub_add byte 59 (by omega)]
        next => contradiction

private theorem encode_codes_info {bytes : List UInt8} {codes : List Nat}
    (encoded : encodeCodes bytes = some codes) :
    codes.length = bytes.length ∧
      (∀ code ∈ codes, code < 64) ∧ codes.filterMap decodeCode = bytes := by
  induction bytes generalizing codes with
  | nil =>
    cases encoded
    simp
  | cons byte bytes ih =>
    cases headResult : byteCode byte with
    | none => simp [encodeCodes, headResult] at encoded
    | some head =>
      cases tailResult : encodeCodes bytes with
      | none => simp [encodeCodes, headResult, tailResult] at encoded
      | some tail =>
        simp [encodeCodes, headResult, tailResult] at encoded
        subst codes
        obtain ⟨tailLength, tailBounds, tailDecoded⟩ := ih tailResult
        obtain ⟨_, headBound, headDecoded⟩ := byte_code_info headResult
        refine ⟨by simp [tailLength], ?_, by simp [headDecoded, tailDecoded]⟩
        intro code present
        rcases List.mem_cons.mp present with rfl | present
        · exact headBound
        · exact tailBounds code present

private theorem pack_codes_bound (codes : List Nat) (fits : ∀ code ∈ codes, code < 64) :
    packCodes codes < 64 ^ codes.length := by
  induction codes with
  | nil => decide
  | cons head tail ih =>
    have first := fits head (by simp)
    have tailBound := ih fun code present => fits code (by simp [present])
    simp only [packCodes, List.length_cons, Nat.pow_succ]
    omega

private theorem unpack_codes_zero (count : Nat) :
    unpackCodes count 0 = List.replicate count 0 := by
  induction count with
  | zero => rfl
  | succ count ih => simp [unpackCodes, List.replicate_succ, ih]

private theorem unpack_pack_codes (codes : List Nat) (count : Nat)
    (bounds : ∀ code ∈ codes, code < 64) (length : codes.length ≤ count) :
    unpackCodes count (packCodes codes) = codes ++ List.replicate (count - codes.length) 0 := by
  induction codes generalizing count with
  | nil => simp [packCodes, unpack_codes_zero]
  | cons head tail ih =>
    cases count with
    | zero => simp at length
    | succ count =>
      have small : head < 64 := bounds head (by simp)
      have tailBounds : ∀ code ∈ tail, code < 64 :=
        fun code present => bounds code (by simp [present])
      have tailLength : tail.length ≤ count := by simpa using length
      have low : (head + 64 * packCodes tail) % 64 = head := by omega
      have high : (head + 64 * packCodes tail) / 64 = packCodes tail := by omega
      simp [packCodes, unpackCodes, low, high, ih count tailBounds tailLength, Nat.succ_sub_succ]

private theorem zero_codes_ignored (count : Nat) :
    (List.replicate count 0).filterMap decodeCode = [] := by
  induction count with
  | zero => rfl
  | succ count ih => simp [List.replicate_succ, decodeCode, ih]

private theorem small_encoding_details {bytes : ByteArray} {word : Word}
    (encoded : encodeSmall bytes = .ok word) :
    ∃ codes : List Nat, codes.length ≤ maxSmallLength ∧
      (∀ code ∈ codes, code < 64) ∧ codes.filterMap decodeCode = bytes.data.toList ∧
      word = Value.pack (BitVec.ofNat 56 (packCodes codes.reverse)) smallTag := by
  unfold encodeSmall at encoded
  split at encoded
  next fits =>
    cases result : encodeCodes bytes.data.toList with
    | none => simp [result] at encoded
    | some codes =>
      simp only [result, Except.ok.injEq] at encoded
      obtain ⟨length, bounds, decoded⟩ := encode_codes_info result
      refine ⟨codes, ?_, bounds, decoded, encoded.symm⟩
      rw [length, Array.length_toList]
      exact fits
  next => contradiction

private theorem pack_small_bound (codes : List Nat) (length : codes.length ≤ maxSmallLength)
    (bounds : ∀ code ∈ codes, code < 64) :
    packCodes codes.reverse < 2 ^ 54 := by
  have digits := pack_codes_bound codes.reverse (by simpa using bounds)
  rw [List.length_reverse] at digits
  exact Nat.lt_of_lt_of_le digits
    (Nat.pow_le_pow_right (by decide : 0 < 64) length)

/-- Packed symbols round-trip to their exact input bytes, including an empty name. -/
theorem decode_encode_small {bytes : ByteArray} {word : Word} (encoded : encodeSmall bytes = .ok word) :
    decodeSmall word = .ok bytes := by
  obtain ⟨codes, length, bounds, decoded, wire⟩ := small_encoding_details encoded
  have fits54 := pack_small_bound codes length bounds
  have fits56 : packCodes codes.reverse < 2 ^ 56 := by omega
  have reverseLength : codes.reverse.length ≤ maxSmallLength := by simpa using length
  have reverseBounds : ∀ code ∈ codes.reverse, code < 64 := by simpa using bounds
  rw [wire]
  simp [decodeSmall, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits56, fits54,
    unpack_pack_codes codes.reverse maxSmallLength reverseBounds reverseLength,
    List.reverse_append, List.filterMap_append, List.reverse_replicate, zero_codes_ignored, decoded]

theorem encode_small_wire {bytes : ByteArray} {word : Word} (encoded : encodeSmall bytes = .ok word) :
    Value.rawTag word = smallTag ∧ (Value.body word).toNat < 2 ^ 54 := by
  obtain ⟨codes, length, bounds, _, wire⟩ := small_encoding_details encoded
  have fits54 := pack_small_bound codes length bounds
  have fits56 : packCodes codes.reverse < 2 ^ 56 := by omega
  simp [wire, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits56, fits54]

theorem compare_bytes_lexicographic (lhs rhs : ByteArray) :
    compareBytes lhs rhs = compare lhs.data.toList rhs.data.toList := by
  rw [compareBytes, ← ByteArray.compare_data_data, Array.compare_eq_compare_toList]

@[simp] theorem compare_bytes_eq_iff (lhs rhs : ByteArray) :
    compareBytes lhs rhs = .eq ↔ lhs = rhs := by
  simp [compareBytes]

private theorem encode_codes_is_some (bytes : List UInt8) :
    (encodeCodes bytes).isSome = true ↔
      ∀ byte ∈ bytes, (byteCode byte).isSome = true := by
  induction bytes with
  | nil => simp [encodeCodes]
  | cons byte rest ih =>
    have casesInfo : (encodeCodes (byte :: rest)).isSome =
        ((byteCode byte).isSome && (encodeCodes rest).isSome) := by
      cases head : byteCode byte <;> cases tail : encodeCodes rest <;>
        simp [encodeCodes, head, tail]
    rw [casesInfo, Bool.and_eq_true_iff, ih]
    simp

theorem validate_object_spec (bytes result : ByteArray) :
    validateObject bytes = .ok result ↔
      result = bytes ∧ bytes.size ≤ maxObjectLength ∧
        (∀ byte ∈ bytes.data.toList, (byteCode byte).isSome = true) := by
  by_cases fits : bytes.size ≤ maxObjectLength
  · rw [← encode_codes_is_some]
    cases coded : encodeCodes bytes.data.toList <;> simp [validateObject, fits, coded, eq_comm]
  · simp [validateObject, fits]

theorem validate_object_ok {bytes result : ByteArray} (checked : validateObject bytes = .ok result) :
    result = bytes ∧ result.size ≤ maxObjectLength := by
  unfold validateObject at checked
  split at checked
  next fits =>
    split at checked
    · cases checked
      exact ⟨rfl, fits⟩
    · contradiction
  next => contradiction

theorem validate_object_too_long {bytes : ByteArray} (outside : maxObjectLength < bytes.size) :
    validateObject bytes = .error invalidInput := by
  simp [validateObject, Nat.not_le_of_lt outside]

theorem encode_small_branch {bytes : ByteArray} {word : Word}
    (fits : bytes.size ≤ maxSmallLength) (encoded : encodeSmall bytes = .ok word) :
    encode bytes = .ok (.small word) := by
  simp [encode, fits, encoded, Except.map]

theorem encode_object_branch {bytes : ByteArray}
    (outside : maxSmallLength < bytes.size) (checked : validateObject bytes = .ok bytes) :
    encode bytes = .ok (.object bytes) := by
  simp [encode, Nat.not_le_of_lt outside, checked, Except.map]

theorem decode_small_bad_tag {word : Word} (wrongTag : Value.rawTag word ≠ smallTag) :
    decodeSmall word = .error invalidInput := by
  simp [decodeSmall, wrongTag]

theorem decode_small_malformed_body {word : Word} (outside : 2 ^ 54 ≤ (Value.body word).toNat) :
    decodeSmall word = .error invalidInput := by
  simp [decodeSmall, Nat.not_lt_of_ge outside]

theorem symbol_len_valid {bytes result : ByteArray} (checked : validateObject bytes = .ok result) :
    symbolLen result = bytes.size ∧ symbolLen result ≤ maxObjectLength := by
  obtain ⟨rfl, fits⟩ := validate_object_ok checked
  exact ⟨rfl, fits⟩

theorem new_from_linear_memory_preserves_bytes {memory : MemoryState} {start count : Nat}
    (fits : start + count ≤ memory.bytes.size) :
    newFromLinearMemory (some memory) start count =
      validateObject (BytesMemory.snapshot memory start count) := by
  rw [newFromLinearMemory, BytesMemory.new_from_linear_memory_ok fits]
  rfl

theorem new_from_linear_memory_copy_error {memory : Option MemoryState} {start count : Nat}
    {trap : Trap} (failed : BytesMemory.newFromLinearMemory memory start count = .error trap) :
    newFromLinearMemory memory start count = .error trap := by
  rw [newFromLinearMemory, failed]
  rfl

theorem copy_to_linear_memory_bytes (memory : MemoryState) (symbol : ByteArray)
    {objectPos guestPos count : Nat}
    (fits : objectPos + count < 2 ^ 32) (objectBounds : objectPos + count ≤ symbol.size)
    (memoryBounds : guestPos + count ≤ memory.bytes.size) :
    let updated := {
      memory with
      bytes := Memory.writeBytes memory.bytes guestPos (BytesMemory.objectSlice symbol objectPos count)
    }
    copyToLinearMemory (some memory) symbol objectPos guestPos count = .ok updated ∧
      (∀ i, i < count → updated.bytes[guestPos + i]? = symbol.data[objectPos + i]?.map UInt8.toBitVec) ∧
      (∀ i, i < guestPos ∨ guestPos + count ≤ i → updated.bytes[i]? = memory.bytes[i]?) := by
  obtain ⟨read, _, _, inside, outside⟩ :=
    BytesMemory.copy_to_linear_memory_ok memory symbol fits objectBounds memoryBounds
  exact ⟨read, inside, outside⟩

theorem read_slice_descriptor_table_overflow (memory : MemoryState) (base index : Nat)
    (overflow : 2 ^ 64 ≤ base + index * 8 + 8) :
    readSliceDescriptor memory base index = .error BytesMemory.objectRangeOverflow := by
  simp [readSliceDescriptor, overflow]

theorem read_slice_descriptor_table_bounds (memory : MemoryState) (base index : Nat)
    (fits : base + index * 8 + 8 < 2 ^ 64)
    (outside : memory.bytes.size < base + index * 8 + 8) :
    readSliceDescriptor memory base index = .error BytesMemory.memoryIndexBounds := by
  simp [readSliceDescriptor, Nat.not_le_of_lt fits, outside]

theorem read_slice_descriptor_snapshot (memory : MemoryState) (base index pointer count : Nat)
    (descriptorFits : base + index * 8 + 8 < 2 ^ 64)
    (descriptorBounds : base + index * 8 + 8 ≤ memory.bytes.size)
    (pointerBytes : Memory.assembleLE (Memory.readBytes memory.bytes (base + index * 8) 4) = pointer)
    (lengthBytes : Memory.assembleLE (Memory.readBytes memory.bytes (base + index * 8 + 4) 4) = count)
    (dataFits : pointer + count < 2 ^ 32) (dataBounds : pointer + count ≤ memory.bytes.size) :
    readSliceDescriptor memory base index = .ok (BytesMemory.snapshot memory pointer count) := by
  simp [readSliceDescriptor, Nat.not_le_of_lt descriptorFits, Nat.not_lt_of_ge descriptorBounds,
    pointerBytes, lengthBytes, Nat.not_le_of_lt dataFits, Nat.not_lt_of_ge dataBounds]

theorem read_slice_descriptor_payload_overflow (memory : MemoryState) (base index pointer count : Nat)
    (descriptorFits : base + index * 8 + 8 < 2 ^ 64)
    (descriptorBounds : base + index * 8 + 8 ≤ memory.bytes.size)
    (pointerBytes : Memory.assembleLE (Memory.readBytes memory.bytes (base + index * 8) 4) = pointer)
    (lengthBytes : Memory.assembleLE (Memory.readBytes memory.bytes (base + index * 8 + 4) 4) = count)
    (overflow : 2 ^ 32 ≤ pointer + count) :
    readSliceDescriptor memory base index = .error BytesMemory.objectRangeOverflow := by
  simp [readSliceDescriptor, Nat.not_le_of_lt descriptorFits, Nat.not_lt_of_ge descriptorBounds,
    pointerBytes, lengthBytes, overflow]

theorem read_slice_descriptor_payload_bounds (memory : MemoryState) (base index pointer count : Nat)
    (descriptorFits : base + index * 8 + 8 < 2 ^ 64)
    (descriptorBounds : base + index * 8 + 8 ≤ memory.bytes.size)
    (pointerBytes : Memory.assembleLE (Memory.readBytes memory.bytes (base + index * 8) 4) = pointer)
    (lengthBytes : Memory.assembleLE (Memory.readBytes memory.bytes (base + index * 8 + 4) 4) = count)
    (dataFits : pointer + count < 2 ^ 32) (outside : memory.bytes.size < pointer + count) :
    readSliceDescriptor memory base index = .error BytesMemory.memoryIndexBounds := by
  simp [readSliceDescriptor, Nat.not_le_of_lt descriptorFits, Nat.not_lt_of_ge descriptorBounds,
    pointerBytes, lengthBytes, Nat.not_le_of_lt dataFits, outside]

theorem scan_slices_length (read : Nat → Except Trap α) {start count : Nat} {items : List α}
    (loaded : scanSlices read start count = .ok items) : items.length = count := by
  induction count generalizing start items with
  | zero =>
    cases loaded
    rfl
  | succ count ih =>
    cases first : read start with
    | error trap => simp [scanSlices, first, Bind.bind, Except.bind] at loaded
    | ok item =>
      cases later : scanSlices read (start + 1) count with
      | error trap => simp [scanSlices, first, later, Bind.bind, Except.bind] at loaded
      | ok rest =>
        simp [scanSlices, first, later, Bind.bind, Except.bind, Pure.pure, Except.pure] at loaded
        subst items
        simp [ih later]

theorem scan_slices_at (read : Nat → Except Trap α) {start count index : Nat} {items : List α}
    {item : α} (loaded : scanSlices read start count = .ok items) (selected : items[index]? = some item) :
    read (start + index) = .ok item := by
  induction count generalizing start items index with
  | zero =>
    cases loaded
    simp at selected
  | succ count ih =>
    cases first : read start with
    | error trap => simp [scanSlices, first, Bind.bind, Except.bind] at loaded
    | ok head =>
      cases later : scanSlices read (start + 1) count with
      | error trap => simp [scanSlices, first, later, Bind.bind, Except.bind] at loaded
      | ok rest =>
        simp [scanSlices, first, later, Bind.bind, Except.bind, Pure.pure, Except.pure] at loaded
        subst items
        cases index with
        | zero =>
          simp at selected
          simpa [selected] using first
        | succ index =>
          have atTail : rest[index]? = some item := by simpa using selected
          simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih later atTail

theorem scan_slices_first_error (read : Nat → Except Trap α) (start count : Nat)
    {trap : Trap} (failed : read start = .error trap) :
    scanSlices read start (count + 1) = .error trap := by
  simp [scanSlices, failed, Bind.bind, Except.bind]

theorem first_index_found {symbol : ByteArray} {slices : List ByteArray} {index : Nat} :
    firstIndex symbol slices = some index ↔
      ∃ bound : index < slices.length,
        slices[index] = symbol ∧ ∀ i, (before : i < index) → slices[i] ≠ symbol := by
  simp [firstIndex, List.findIdx?_eq_some_iff_getElem]

theorem first_index_missing {symbol : ByteArray} {slices : List ByteArray} :
    firstIndex symbol slices = none ↔ symbol ∉ slices := by
  simp only [firstIndex, List.findIdx?_eq_none_iff, beq_eq_false_iff_ne]
  constructor
  · intro absent present
    exact absent symbol present rfl
  · intro absent bytes present equal
    exact absent (equal ▸ present)

theorem index_memory_scan_error {memory : MemoryState} {symbol : ByteArray} {base count : Nat}
    {trap : Trap} (failed : scanSlices (readSliceDescriptor memory base) 0 count = .error trap) :
    indexInLinearMemory (some memory) symbol base count = .error trap := by
  simp [indexInLinearMemory, failed, Bind.bind, Except.bind]

theorem index_memory_found {memory : MemoryState} {symbol : ByteArray} {base count index : Nat}
    {slices : List ByteArray}
    (loaded : scanSlices (readSliceDescriptor memory base) 0 count = .ok slices)
    (first : firstIndex symbol slices = some index) (fits : index < 2 ^ 32) :
    indexInLinearMemory (some memory) symbol base count = .ok index := by
  simp [indexInLinearMemory, loaded, first, fits, Bind.bind, Except.bind]

theorem index_memory_missing {memory : MemoryState} {symbol : ByteArray} {base count : Nat}
    {slices : List ByteArray}
    (loaded : scanSlices (readSliceDescriptor memory base) 0 count = .ok slices)
    (missing : symbol ∉ slices) :
    indexInLinearMemory (some memory) symbol base count = .error missingValue := by
  simp [indexInLinearMemory, loaded, first_index_missing.2 missing, Bind.bind, Except.bind]

/-- A successful guest index reads the sought symbol at the first matching descriptor. -/
theorem index_memory_first_match {memory : MemoryState} {symbol : ByteArray} {base count index : Nat}
    (found : indexInLinearMemory (some memory) symbol base count = .ok index) :
    index < count ∧ readSliceDescriptor memory base index = .ok symbol ∧
      (∀ earlier, earlier < index →
        ∃ other : ByteArray, readSliceDescriptor memory base earlier = .ok other ∧ other ≠ symbol) := by
  cases loaded : scanSlices (readSliceDescriptor memory base) 0 count with
  | error trap => simp [index_memory_scan_error loaded] at found
  | ok slices =>
    cases search : firstIndex symbol slices with
    | none => simp [indexInLinearMemory, loaded, search, Bind.bind, Except.bind] at found
    | some candidate =>
      by_cases fits : candidate < 2 ^ 32
      · have result := index_memory_found loaded search fits
        rw [result] at found
        cases found
        obtain ⟨bound, equal, earlier⟩ := first_index_found.mp search
        have length := scan_slices_length (readSliceDescriptor memory base) loaded
        refine ⟨by omega, ?_, ?_⟩
        · have selected : slices[index]? = some symbol := by
            rw [List.getElem?_eq_getElem bound, equal]
          simpa using scan_slices_at (readSliceDescriptor memory base) loaded selected
        · intro i before
          have valid : i < slices.length := Nat.lt_trans before bound
          refine ⟨slices[i], ?_, earlier i before⟩
          have selected : slices[i]? = some slices[i] := List.getElem?_eq_getElem valid
          simpa using scan_slices_at (readSliceDescriptor memory base) loaded selected
      · simp [indexInLinearMemory, loaded, search, fits, Bind.bind, Except.bind] at found

end SorobanLean.Host.SymbolCodec
