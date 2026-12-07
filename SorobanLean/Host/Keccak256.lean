import Std

namespace SorobanLean.Host.Keccak256

abbrev State := Vector UInt64 25

def rate : Nat := 136

private def roundConstants : List UInt64 :=
  [0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
   0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
   0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
   0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
   0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
   0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

private def rotationOffsets : State :=
  #v[0, 1, 62, 28, 27,
     36, 44, 6, 55, 20,
     3, 10, 43, 25, 39,
     41, 45, 15, 21, 8,
     18, 2, 61, 56, 14]

private def rotateLeft (word shift : UInt64) : UInt64 :=
  (word <<< shift) ||| (word >>> (64 - shift))

private def laneIndex (x y : Fin 5) : Fin 25 :=
  ⟨x.val + 5 * y.val, by
    have := x.isLt
    have := y.isLt
    omega⟩

private def coord (value : Nat) : Fin 5 :=
  ⟨value % 5, Nat.mod_lt _ (by decide)⟩

private def row (i : Fin 25) : Fin 5 :=
  ⟨i.val / 5, by have := i.isLt; omega⟩

private def theta (state : State) : State :=
  let columns : Vector UInt64 5 := Vector.ofFn fun x =>
    state[laneIndex x 0] ^^^ state[laneIndex x 1] ^^^ state[laneIndex x 2] ^^^
    state[laneIndex x 3] ^^^ state[laneIndex x 4]
  Vector.ofFn fun i =>
    let x := (coord i.val).val
    state[i] ^^^ columns[coord (x + 4)] ^^^ rotateLeft columns[coord (x + 1)] 1

private def rhoPi (state : State) : State :=
  Vector.ofFn fun i =>
    let x := coord i.val
    let y := row i
    -- The source lane for destination (x, y) is ((x + 3*y) mod 5, x).
    let source := laneIndex (coord (x.val + 3 * y.val)) x
    rotateLeft state[source] rotationOffsets[source]

private def chi (state : State) : State :=
  Vector.ofFn fun i =>
    let x := (coord i.val).val
    let y := row i
    state[i] ^^^ ((~~~state[laneIndex (coord (x + 1)) y]) &&&
      state[laneIndex (coord (x + 2)) y])

private def round (state : State) (constant : UInt64) : State :=
  let mixed := chi (rhoPi (theta state))
  mixed.set 0 (mixed[0] ^^^ constant)

def blockCount (inputSize : Nat) : Nat := inputSize / rate + 1

private def spongePaddedByte (input : ByteArray) (rate : Nat) (suffix : UInt8)
    (blockCount offset : Nat) : UInt8 :=
  if offset < input.size then
    input[offset]!
  else
    (if offset == input.size then suffix else 0) |||
      (if offset + 1 == blockCount * rate then 0x80 else 0)

def paddedByte (input : ByteArray) (blockCount offset : Nat) : UInt8 :=
  spongePaddedByte input rate 0x01 blockCount offset

theorem input_fits_padded_blocks (inputSize : Nat) : inputSize < blockCount inputSize * rate := by
  have divided := Nat.mod_add_div inputSize rate
  have remainder := Nat.mod_lt inputSize (by decide : 0 < rate)
  simp [blockCount, rate] at divided remainder ⊢
  omega

theorem padded_byte_payload (input : ByteArray) (offset : Nat) (inside : offset < input.size) :
    paddedByte input (blockCount input.size) offset = input[offset]! := by
  simp [paddedByte, spongePaddedByte, inside]

theorem padded_byte_fused (input : ByteArray)
    (last : input.size + 1 = blockCount input.size * rate) :
    paddedByte input (blockCount input.size) input.size = 0x81 := by
  simp [paddedByte, spongePaddedByte, last]

theorem padded_byte_suffix (input : ByteArray)
    (separate : input.size + 1 ≠ blockCount input.size * rate) :
    paddedByte input (blockCount input.size) input.size = 0x01 := by
  simp [paddedByte, spongePaddedByte, separate]

theorem padded_byte_end (input : ByteArray) (offset : Nat) (after : input.size < offset)
    (last : offset + 1 = blockCount input.size * rate) :
    paddedByte input (blockCount input.size) offset = 0x80 := by
  simp [paddedByte, spongePaddedByte, Nat.not_lt_of_ge (Nat.le_of_lt after), Nat.ne_of_gt after, last]

def permute (state : State) : State :=
  roundConstants.foldl round state

private def absorb (rate : Nat)
    (padding : Nat → UInt8) (state : State) (block : Nat) : State :=
  let mixed : State := Vector.ofFn fun i =>
    if i.val < rate / 8 then
      let base := block * rate + 8 * i.val
      let word := (List.range 8).foldl (fun word byte =>
        word ||| ((padding (base + byte)).toUInt64 <<<
          UInt64.ofNat (8 * byte))) (0 : UInt64)
      state[i] ^^^ word
    else
      state[i]
  permute mixed

/-- Absorb a byte string with a Keccak delimited suffix and pad10*1. -/
def absorbSponge (input : ByteArray) (rate : Nat) (suffix : UInt8) : State :=
  let blocks := input.size / rate + 1
  let padding := spongePaddedByte input rate suffix blocks
  (List.range blocks).foldl (absorb rate padding) (Vector.replicate 25 0)

/-- Extract a little-endian byte from a Keccak-f[1600] state at byte offset `offset`. -/
def squeezeByte (state : State) (offset : Nat) : UInt8 :=
  (state.toArray[offset / 8]! >>> UInt64.ofNat (8 * (offset % 8))).toUInt8

/-- Legacy Keccak-256 as used by Soroban, with a 1088-bit rate, suffix 0x01,
    little-endian lanes, and Keccak-f[1600]. -/
def digest (input : ByteArray) : ByteArray :=
  let state := absorbSponge input rate 0x01
  ⟨Array.ofFn (n := 32) fun i => squeezeByte state i.val⟩

@[simp] theorem digest_size (input : ByteArray) : (digest input).size = 32 := by
  exact Array.size_ofFn

end SorobanLean.Host.Keccak256
