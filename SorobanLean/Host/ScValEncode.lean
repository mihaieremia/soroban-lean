import SorobanLean.Host.Int256Codec
import SorobanLean.Host.ValueOrder

namespace SorobanLean.Host.ScValEncode

/-!
Canonical XDR byte layout for the ScVal variants represented by RuntimeVal.
The input is a decoded, validated value with representable lengths and
ordered map entries. Guest admission and the host's budget and XDR limits
belong to the calling layer.
-/

/-- The given number of bytes, most significant byte first. -/
def writeBE (width value : Nat) : ByteArray :=
  ⟨((Wasm.Memory.disassembleLE value width).reverse.map UInt8.ofBitVec).toArray⟩

def writeU32 (value : Nat) : ByteArray := writeBE 4 value

def paddingLength (length : Nat) : Nat := (4 - length % 4) % 4

/-- XDR variable-length opaque values use a length word and zero padding. -/
def encodeOpaque (bytes : ByteArray) : ByteArray :=
  writeU32 bytes.size ++ bytes ++ ⟨Array.replicate (paddingLength bytes.size) 0⟩

private def presentArrayHeader (count : Nat) : ByteArray := writeU32 1 ++ writeU32 count

mutual
  /-- Append a complete ScVal, reusing the output buffer for nested sequences. -/
  def appendValue (value : RuntimeVal) (buffer : ByteArray) : ByteArray :=
    let buffer := buffer ++ writeU32 (ValueOrder.typeRank value)
    match value with
    | .void => buffer
    | .bool flag => buffer ++ writeU32 (if flag then 1 else 0)
    | .error error => buffer ++ writeU32 error.kind.toNat ++ writeU32 error.code.toNat
    | .u32 bits | .i32 bits => buffer ++ writeU32 bits.toNat
    | .u64 bits | .i64 bits | .timepoint bits | .duration bits => buffer ++ writeBE 8 bits.toNat
    | .int128 _ bits => buffer ++ writeBE 16 bits.toNat
    | .int256 _ bits => buffer ++ writeBE 32 bits.toNat
    | .bytes bytes | .string bytes | .symbol bytes | .executableTag bytes =>
        buffer ++ encodeOpaque bytes
    | .vector items => appendVector items (buffer ++ presentArrayHeader items.length)
    | .map entries => appendMap entries (buffer ++ presentArrayHeader entries.length)
    | .address account => buffer ++ writeU32 0 ++ writeU32 0 ++ writeBE 32 account.toNat
    | .contractAddress contract => buffer ++ writeU32 1 ++ writeBE 32 contract.toNat
    | .muxedAccount key id => buffer ++ writeU32 2 ++ writeBE 8 id.toNat ++ writeBE 32 key.toNat
    | .muxedContract hash id => buffer ++ writeU32 5 ++ writeBE 8 id.toNat ++ writeBE 32 hash.toNat
  termination_by sizeOf value
  decreasing_by all_goals (simp_wf <;> omega)

  def appendVector : List RuntimeVal → ByteArray → ByteArray
    | [], buffer => buffer
    | item :: rest, buffer => appendVector rest (appendValue item buffer)
  termination_by items _ => sizeOf items
  decreasing_by all_goals (simp_wf <;> omega)

  def appendMap : List (RuntimeVal × RuntimeVal) → ByteArray → ByteArray
    | [], buffer => buffer
    | (key, value) :: rest, buffer => appendMap rest (appendValue value (appendValue key buffer))
  termination_by entries _ => sizeOf entries
  decreasing_by all_goals (simp_wf <;> omega)
end

def encode (value : RuntimeVal) : ByteArray := appendValue value ByteArray.empty

@[simp] theorem write_be_size (width value : Nat) : (writeBE width value).size = width := by
  simp [writeBE, ← ByteArray.size_data]

@[simp] theorem write_u32_size (value : Nat) : (writeU32 value).size = 4 := by
  simp [writeU32]

theorem write_be_nat (width value : Nat) :
    Int256Codec.bigEndianNat (writeBE width value) = value % 256 ^ width := by
  simpa [Int256Codec.bigEndianNat, writeBE, List.map_map, Function.comp_def]
    using Wasm.Memory.assemble_disassemble value width

/-- Writing exactly the width of a byte array recovers the original
bytes from their unsigned big-endian value. -/
theorem write_be_of_bytes (bytes : ByteArray) :
    writeBE bytes.size (Int256Codec.bigEndianNat bytes) = bytes := by
  have length : (bytes.data.toList.map UInt8.toBitVec).reverse.length = bytes.size := by
    simp [ByteArray.size_data]
  unfold writeBE Int256Codec.bigEndianNat
  rw [← length, Int256Codec.disassemble_assemble]
  cases bytes
  simp [List.map_map, Function.comp_def]

theorem write_be_index (width value index : Nat) (inBounds : index < width) :
    (writeBE width value).data.toList[index]? = some (UInt8.ofNat (value / 256 ^ (width - 1 - index))) := by
  have inside : index < (Wasm.Memory.disassembleLE value width).length := by simpa using inBounds
  have reverseInside : width - 1 - index < width := by omega
  simp only [writeBE, List.toList_toArray, List.getElem?_map]
  rw [List.getElem?_reverse inside, Wasm.Memory.disassembleLE_length,
    Wasm.Memory.disassembleLE_get _ reverseInside]
  rfl

theorem padding_length_lt (length : Nat) : paddingLength length < 4 :=
  Nat.mod_lt _ (by decide)

theorem opaque_size (bytes : ByteArray) :
    (encodeOpaque bytes).size = 4 + bytes.size + paddingLength bytes.size := by
  simp only [encodeOpaque, ByteArray.size_append, write_u32_size]
  change 4 + bytes.size + (Array.replicate (paddingLength bytes.size) (0 : UInt8)).size = _
  rw [Array.size_replicate]

theorem opaque_word_aligned (bytes : ByteArray) : (encodeOpaque bytes).size % 4 = 0 := by
  rw [opaque_size]
  unfold paddingLength
  omega

theorem opaque_payload (bytes : ByteArray) :
    (encodeOpaque bytes).extract 4 (4 + bytes.size) = bytes := by
  unfold encodeOpaque
  have endOfPayload : 4 + bytes.size = (writeU32 bytes.size ++ bytes).size := by
    rw [ByteArray.size_append, write_u32_size]
  rw [endOfPayload, ByteArray.extract_append_size_left]
  exact ByteArray.extract_append_eq_right (by simp) (ByteArray.size_append)

theorem opaque_length_word (bytes : ByteArray) :
    (encodeOpaque bytes).extract 0 4 = writeU32 bytes.size := by
  rw [encodeOpaque, ByteArray.append_assoc]
  exact ByteArray.extract_append_eq_left (by simp)

theorem opaque_zero_padding (bytes : ByteArray) :
    (encodeOpaque bytes).extract (4 + bytes.size) (4 + bytes.size + paddingLength bytes.size) =
      ⟨Array.replicate (paddingLength bytes.size) 0⟩ := by
  unfold encodeOpaque
  refine ByteArray.extract_append_eq_right ?_ ?_
  · simp [ByteArray.size_append]
  · simp only [ByteArray.size_append, write_u32_size]
    change _ = 4 + bytes.size + (Array.replicate (paddingLength bytes.size) (0 : UInt8)).size
    rw [Array.size_replicate]

mutual
  theorem append_value_prepend (value : RuntimeVal) (initial trailing : ByteArray) :
      appendValue value (initial ++ trailing) = initial ++ appendValue value trailing := by
    cases value
    case vector items =>
      simp only [appendValue]
      rw [ByteArray.append_assoc, ByteArray.append_assoc, append_vector_prepend]
      simp only [ByteArray.append_assoc]
    case map entries =>
      simp only [appendValue]
      rw [ByteArray.append_assoc, ByteArray.append_assoc, append_map_prepend]
      simp only [ByteArray.append_assoc]
    all_goals simp only [appendValue, ByteArray.append_assoc]
  termination_by sizeOf value
  decreasing_by all_goals (simp_wf <;> omega)

  theorem append_vector_prepend (items : List RuntimeVal) (initial trailing : ByteArray) :
      appendVector items (initial ++ trailing) = initial ++ appendVector items trailing := by
    cases items with
    | nil => simp only [appendVector]
    | cons item rest =>
      simp only [appendVector]
      rw [append_value_prepend, append_vector_prepend]
  termination_by sizeOf items
  decreasing_by all_goals (simp_wf <;> omega)

  theorem append_map_prepend (entries : List (RuntimeVal × RuntimeVal)) (initial trailing : ByteArray) :
      appendMap entries (initial ++ trailing) = initial ++ appendMap entries trailing := by
    cases entries with
    | nil => simp only [appendMap]
    | cons pair rest =>
      rcases pair with ⟨key, value⟩
      simp only [appendMap]
      rw [append_value_prepend, append_value_prepend, append_map_prepend]
  termination_by sizeOf entries
  decreasing_by all_goals (simp_wf <;> omega)
end

theorem append_value_spec (value : RuntimeVal) (initial : ByteArray) :
    appendValue value initial = initial ++ encode value := by
  simpa only [ByteArray.append_empty, encode] using
    append_value_prepend value initial ByteArray.empty

theorem append_vector_spec (items : List RuntimeVal) (initial : ByteArray) :
    appendVector items initial = initial ++ appendVector items ByteArray.empty := by
  simpa only [ByteArray.append_empty] using append_vector_prepend items initial ByteArray.empty

theorem append_map_spec (entries : List (RuntimeVal × RuntimeVal)) (initial : ByteArray) :
    appendMap entries initial = initial ++ appendMap entries ByteArray.empty := by
  simpa only [ByteArray.append_empty] using append_map_prepend entries initial ByteArray.empty

theorem encode_discriminant (value : RuntimeVal) :
    (encode value).extract 0 4 = writeU32 (ValueOrder.typeRank value) := by
  have tagStarts : ∃ payload, encode value = writeU32 (ValueOrder.typeRank value) ++ payload := by
    cases value <;> simp only [encode, appendValue, ByteArray.empty_append]
    case void => exact ⟨ByteArray.empty, ByteArray.append_empty.symm⟩
    case vector items =>
      rw [append_vector_spec, ByteArray.append_assoc]
      exact ⟨_, rfl⟩
    case map entries =>
      rw [append_map_spec, ByteArray.append_assoc]
      exact ⟨_, rfl⟩
    all_goals
      try simp only [ByteArray.append_assoc]
      exact ⟨_, rfl⟩
  obtain ⟨payload, encoded⟩ := tagStarts
  rw [encoded]
  exact ByteArray.extract_append_eq_left (by simp)

theorem encode_at_least_discriminant (value : RuntimeVal) : 4 ≤ (encode value).size := by
  have size := congrArg ByteArray.size (encode_discriminant value)
  simp [ByteArray.size_extract] at size
  omega

mutual
  theorem append_value_word_aligned (value : RuntimeVal) (buffer : ByteArray)
      (aligned : buffer.size % 4 = 0) : (appendValue value buffer).size % 4 = 0 := by
    cases value
    case vector items =>
      rw [appendValue]
      exact append_vector_word_aligned items _ (by
        simp [ByteArray.size_append, presentArrayHeader, Nat.add_mod, aligned])
    case map entries =>
      rw [appendValue]
      exact append_map_word_aligned entries _ (by
        simp [ByteArray.size_append, presentArrayHeader, Nat.add_mod, aligned])
    all_goals
      simp [appendValue, ByteArray.size_append, Nat.add_mod, aligned, opaque_word_aligned]
  termination_by sizeOf value
  decreasing_by all_goals (simp_wf <;> omega)

  theorem append_vector_word_aligned (items : List RuntimeVal) (buffer : ByteArray)
      (aligned : buffer.size % 4 = 0) : (appendVector items buffer).size % 4 = 0 := by
    cases items with
    | nil => simpa only [appendVector] using aligned
    | cons item rest =>
      rw [appendVector]
      exact append_vector_word_aligned rest _ (append_value_word_aligned item buffer aligned)
  termination_by sizeOf items
  decreasing_by all_goals (simp_wf <;> omega)

  theorem append_map_word_aligned (entries : List (RuntimeVal × RuntimeVal)) (buffer : ByteArray)
      (aligned : buffer.size % 4 = 0) : (appendMap entries buffer).size % 4 = 0 := by
    cases entries with
    | nil => simpa only [appendMap] using aligned
    | cons pair rest =>
      rcases pair with ⟨key, value⟩
      rw [appendMap]
      exact append_map_word_aligned rest _ <|
        append_value_word_aligned value _ (append_value_word_aligned key buffer aligned)
  termination_by sizeOf entries
  decreasing_by all_goals (simp_wf <;> omega)
end

theorem encode_word_aligned (value : RuntimeVal) : (encode value).size % 4 = 0 :=
  append_value_word_aligned value ByteArray.empty rfl

theorem encode_void : encode .void = writeU32 1 := by
  simp [encode, appendValue, ValueOrder.typeRank]

theorem encode_error (error : ScError) :
    encode (.error error) = writeU32 2 ++ writeU32 error.kind.toNat ++ writeU32 error.code.toNat := by
  simp [encode, appendValue, ValueOrder.typeRank]

theorem encode_i32 (bits : BitVec 32) :
    encode (.i32 bits) = writeU32 4 ++ writeU32 bits.toNat := by
  simp [encode, appendValue, ValueOrder.typeRank]

theorem encode_bytes (bytes : ByteArray) :
    encode (.bytes bytes) = writeU32 13 ++ encodeOpaque bytes := by
  simp [encode, appendValue, ValueOrder.typeRank]

theorem encode_executableTag (bytes : ByteArray) :
    encode (.executableTag bytes) = writeU32 22 ++ encodeOpaque bytes := by
  simp [encode, appendValue, ValueOrder.typeRank]

theorem encode_string (bytes : ByteArray) :
    encode (.string bytes) = writeU32 14 ++ encodeOpaque bytes := by
  simp [encode, appendValue, ValueOrder.typeRank]

theorem encode_symbol (bytes : ByteArray) :
    encode (.symbol bytes) = writeU32 15 ++ encodeOpaque bytes := by
  simp [encode, appendValue, ValueOrder.typeRank]

theorem encode_vector (items : List RuntimeVal) :
    encode (.vector items) = appendVector items (writeU32 16 ++ writeU32 1 ++ writeU32 items.length) := by
  simp [encode, appendValue, ValueOrder.typeRank, presentArrayHeader, ByteArray.append_assoc]

theorem encode_map (entries : List (RuntimeVal × RuntimeVal)) :
    encode (.map entries) = appendMap entries
      (writeU32 17 ++ writeU32 1 ++ writeU32 entries.length) := by
  simp [encode, appendValue, ValueOrder.typeRank, presentArrayHeader, ByteArray.append_assoc]

theorem encode_account (key : BitVec 256) :
    encode (.address key) = writeU32 18 ++ writeU32 0 ++ writeU32 0 ++ writeBE 32 key.toNat := by
  simp [encode, appendValue, ValueOrder.typeRank]

theorem encode_contract_address (hash : BitVec 256) :
    encode (.contractAddress hash) = writeU32 18 ++ writeU32 1 ++ writeBE 32 hash.toNat := by
  simp [encode, appendValue, ValueOrder.typeRank]

theorem encode_muxed_account (key : BitVec 256) (id : BitVec 64) :
    encode (.muxedAccount key id) = writeU32 18 ++ writeU32 2 ++ writeBE 8 id.toNat ++
      writeBE 32 key.toNat := by
  simp [encode, appendValue, ValueOrder.typeRank]

theorem encode_muxed_contract (hash : BitVec 256) (id : BitVec 64) :
    encode (.muxedContract hash id) = writeU32 18 ++ writeU32 5 ++ writeBE 8 id.toNat ++
      writeBE 32 hash.toNat := by
  simp [encode, appendValue, ValueOrder.typeRank]

end SorobanLean.Host.ScValEncode
