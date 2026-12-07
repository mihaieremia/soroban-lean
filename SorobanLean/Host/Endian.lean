import Std

namespace SorobanLean.Host.Endian

abbrev Byte := BitVec 8

def assembleLE : List Byte → Nat
  | [] => 0
  | byte :: bytes => byte.toNat + 256 * assembleLE bytes

def disassembleLE (value : Nat) : Nat → List Byte
  | 0 => []
  | count + 1 => BitVec.ofNat 8 value :: disassembleLE (value / 256) count

@[simp] theorem disassembleLE_length (value count : Nat) :
    (disassembleLE value count).length = count := by
  induction count generalizing value with
  | zero => rfl
  | succ i ih => simp [disassembleLE, ih]

theorem disassembleLE_get (value : Nat) {count i : Nat} (index : i < count) :
    (disassembleLE value count)[i]? = some (BitVec.ofNat 8 (value / 256 ^ i)) := by
  induction count generalizing value i with
  | zero => simp at index
  | succ count ih =>
    cases i with
    | zero => simp [disassembleLE]
    | succ i =>
      rw [disassembleLE, List.getElem?_cons_succ, ih _ (by omega), Nat.div_div_eq_div_mul, Nat.pow_succ']

theorem assembleLE_lt (bytes : List Byte) : assembleLE bytes < 256 ^ bytes.length := by
  induction bytes with
  | nil => decide
  | cons byte bytes ih =>
    have hbyte : byte.toNat < 256 := byte.isLt
    simp only [assembleLE, List.length_cons, Nat.pow_succ']; omega

theorem assemble_disassemble (value count : Nat) :
    assembleLE (disassembleLE value count) = value % 256 ^ count := by
  induction count generalizing value with
  | zero => simp [disassembleLE, assembleLE, Nat.mod_one]
  | succ count ih =>
    simp only [disassembleLE, assembleLE, BitVec.toNat_ofNat, ih]
    rw [Nat.pow_succ' (m := 256) (n := count)]
    exact Nat.mod_mul.symm

/-- Assembling and disassembling at the same width preserves every byte. -/
theorem disassemble_assemble (bytes : List Byte) :
    disassembleLE (assembleLE bytes) bytes.length = bytes := by
  induction bytes with
  | nil => rfl
  | cons byte rest ih =>
    simp only [assembleLE, disassembleLE, List.length_cons]
    have byteBound : byte.toNat < 256 := byte.isLt
    have head : BitVec.ofNat 8 (byte.toNat + 256 * assembleLE rest) = byte := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
    have tail : (byte.toNat + 256 * assembleLE rest) / 256 = assembleLE rest := by omega
    rw [head, tail, ih]

/-- Read a byte array as an unsigned little-endian natural number. -/
def readLE (bytes : ByteArray) : Nat :=
  assembleLE (bytes.data.toList.map UInt8.toBitVec)

/-- Write a natural number in little-endian byte order, truncated/zero-padded to `width` bytes. -/
def writeLE (width value : Nat) : ByteArray :=
  ⟨((disassembleLE value width).map UInt8.ofBitVec).toArray⟩

/-- Read a byte array as an unsigned big-endian natural number. -/
def readBE (bytes : ByteArray) : Nat :=
  assembleLE (bytes.data.toList.map UInt8.toBitVec).reverse

/-- Write a natural number in big-endian byte order, truncated/zero-padded to `width` bytes. -/
def writeBE (width value : Nat) : ByteArray :=
  ⟨((disassembleLE value width).reverse.map UInt8.ofBitVec).toArray⟩

@[simp] theorem writeLE_size (width value : Nat) : (writeLE width value).size = width := by
  simp [writeLE, ← ByteArray.size_data]

@[simp] theorem writeBE_size (width value : Nat) : (writeBE width value).size = width := by
  simp [writeBE, ← ByteArray.size_data]

theorem readLE_lt (bytes : ByteArray) : readLE bytes < 256 ^ bytes.size := by
  simpa [readLE, ByteArray.size_data] using assembleLE_lt (bytes.data.toList.map UInt8.toBitVec)

theorem readBE_lt (bytes : ByteArray) : readBE bytes < 256 ^ bytes.size := by
  simpa [readBE, ByteArray.size_data] using
    assembleLE_lt (bytes.data.toList.map UInt8.toBitVec).reverse

theorem readLE_writeLE (width value : Nat) : readLE (writeLE width value) = value % 256 ^ width := by
  simpa [readLE, writeLE, List.map_map, Function.comp_def] using assemble_disassemble value width

theorem readBE_writeBE (width value : Nat) : readBE (writeBE width value) = value % 256 ^ width := by
  simpa [readBE, writeBE, List.map_map, Function.comp_def] using assemble_disassemble value width

theorem writeLE_readLE (bytes : ByteArray) : writeLE bytes.size (readLE bytes) = bytes := by
  have length : (bytes.data.toList.map UInt8.toBitVec).length = bytes.size := by
    simp [ByteArray.size_data]
  unfold writeLE readLE; rw [← length, disassemble_assemble]
  cases bytes; simp [List.map_map, Function.comp_def]

theorem writeBE_readBE (bytes : ByteArray) : writeBE bytes.size (readBE bytes) = bytes := by
  have length : (bytes.data.toList.map UInt8.toBitVec).reverse.length = bytes.size := by
    simp [ByteArray.size_data]
  unfold writeBE readBE; rw [← length, disassemble_assemble]
  cases bytes; simp [List.map_map, Function.comp_def]

theorem writeLE_index (width value index : Nat) (inBounds : index < width) :
    (writeLE width value).data.toList[index]? = some (UInt8.ofNat (value / 256 ^ index)) := by
  simp only [writeLE, List.toList_toArray, List.getElem?_map, disassembleLE_get _ inBounds]; rfl

theorem writeBE_index (width value index : Nat) (inBounds : index < width) :
    (writeBE width value).data.toList[index]? =
      some (UInt8.ofNat (value / 256 ^ (width - 1 - index))) := by
  have inside : index < (disassembleLE value width).length := by simpa using inBounds
  simp only [writeBE, List.toList_toArray, List.getElem?_map]
  rw [List.getElem?_reverse inside, disassembleLE_length, disassembleLE_get _ (by omega)]; rfl

/-! ### Shared Merkle-Damgård Big-Endian Padding -/

/-- Number of `blockSize`-byte blocks for the message, `0x80` marker, and `lenWidth` length bytes. -/
def mdBlockCount (blockSize lenWidth messageSize : Nat) : Nat :=
  (messageSize + lenWidth) / blockSize + 1

/-- Byte offset where the `lenWidth`-byte big-endian bit length begins. -/
def mdLengthOffset (blockSize lenWidth messageSize : Nat) : Nat :=
  mdBlockCount blockSize lenWidth messageSize * blockSize - lenWidth

theorem md_marker_lt_lengthOffset (blockSize lenWidth messageSize : Nat)
    (h : lenWidth < blockSize) :
    messageSize < mdLengthOffset blockSize lenWidth messageSize := by
  unfold mdLengthOffset mdBlockCount
  have hmod := Nat.mod_lt (messageSize + lenWidth) (by omega : 0 < blockSize)
  have hdiv := Nat.div_add_mod (messageSize + lenWidth) blockSize
  have hmul : blockSize * ((messageSize + lenWidth) / blockSize) =
      ((messageSize + lenWidth) / blockSize) * blockSize := Nat.mul_comm _ _
  rw [Nat.add_mul, Nat.one_mul]; omega

theorem md_lengthOffset_add (blockSize lenWidth messageSize : Nat)
    (h : lenWidth ≤ blockSize) :
    mdLengthOffset blockSize lenWidth messageSize + lenWidth =
      mdBlockCount blockSize lenWidth messageSize * blockSize := by
  unfold mdLengthOffset mdBlockCount
  have hle : blockSize ≤ ((messageSize + lenWidth) / blockSize + 1) * blockSize :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  omega

theorem md_padding_minimal (blockSize lenWidth messageSize blocks : Nat)
    (_ : 0 < blockSize) (fits : messageSize + (lenWidth + 1) ≤ blocks * blockSize) :
    mdBlockCount blockSize lenWidth messageSize ≤ blocks := by
  unfold mdBlockCount
  have hlt : (messageSize + lenWidth) / blockSize < blocks :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  omega

/-- Big-endian Merkle-Damgård padded byte at index `i`. -/
def padBE (blockSize lenWidth : Nat) (message : ByteArray)
    (i : Fin (mdBlockCount blockSize lenWidth message.size * blockSize)) : UInt8 :=
  if h : i.val < message.size then message[i.val]
  else if i.val = message.size then 0x80
  else if i.val < mdLengthOffset blockSize lenWidth message.size then 0
  else UInt8.ofNat
    ((message.size * 8) / 256 ^ (lenWidth - 1 - (i.val - mdLengthOffset blockSize lenWidth message.size)))

theorem padBE_message (blockSize lenWidth : Nat) (message : ByteArray)
    (i : Fin (mdBlockCount blockSize lenWidth message.size * blockSize))
    (h : i.val < message.size) : padBE blockSize lenWidth message i = message[i.val] := by
  simp [padBE, h]

theorem padBE_marker (blockSize lenWidth : Nat) (message : ByteArray)
    (i : Fin (mdBlockCount blockSize lenWidth message.size * blockSize))
    (h : i.val = message.size) : padBE blockSize lenWidth message i = 0x80 := by
  simp [padBE, h]

theorem padBE_zero (blockSize lenWidth : Nat) (message : ByteArray)
    (i : Fin (mdBlockCount blockSize lenWidth message.size * blockSize))
    (afterMarker : message.size < i.val)
    (beforeLength : i.val < mdLengthOffset blockSize lenWidth message.size) :
    padBE blockSize lenWidth message i = 0 := by
  simp [padBE, show ¬ i.val < message.size by omega, show i.val ≠ message.size by omega, beforeLength]

theorem padBE_length (blockSize lenWidth : Nat) (h : lenWidth < blockSize) (message : ByteArray)
    (i : Fin (mdBlockCount blockSize lenWidth message.size * blockSize))
    (geLen : mdLengthOffset blockSize lenWidth message.size ≤ i.val) :
    padBE blockSize lenWidth message i =
      UInt8.ofNat ((message.size * 8) / 256 ^
        (lenWidth - 1 - (i.val - mdLengthOffset blockSize lenWidth message.size))) := by
  have marker := md_marker_lt_lengthOffset blockSize lenWidth message.size h
  simp [padBE, show ¬ i.val < message.size by omega, show i.val ≠ message.size by omega,
    Nat.not_lt_of_ge geLen]

def mdBlock (blockSize lenWidth : Nat) (message : ByteArray)
    (index : Fin (mdBlockCount blockSize lenWidth message.size)) : Vector UInt8 blockSize :=
  Vector.ofFn fun i =>
    padBE blockSize lenWidth message
      ⟨index.val * blockSize + i.val, by
        have hmul := Nat.mul_le_mul_right blockSize index.isLt
        rw [Nat.succ_mul] at hmul; have := i.isLt; omega⟩

end SorobanLean.Host.Endian
