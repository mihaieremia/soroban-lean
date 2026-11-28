import Std

namespace SorobanLean.Host.Sha256

/-! SHA-256 as specified in FIPS 180-4, sections 5.1.1 and 6.2.2. -/

private def rotateRight (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def roundConstants : Vector UInt32 64 :=
  #v[0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
     0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
     0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
     0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
     0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
     0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
     0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
     0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

private abbrev HashState := Vector UInt32 8

private def hashRound (state : HashState) (constant word : UInt32) : HashState :=
  let a := state[0]
  let b := state[1]
  let c := state[2]
  let d := state[3]
  let e := state[4]
  let f := state[5]
  let g := state[6]
  let h := state[7]
  let sigma1 := rotateRight e 6 ^^^ rotateRight e 11 ^^^ rotateRight e 25
  let choose := (e &&& f) ^^^ ((~~~e) &&& g)
  let temp1 := h + sigma1 + choose + constant + word
  let sigma0 := rotateRight a 2 ^^^ rotateRight a 13 ^^^ rotateRight a 22
  let majority := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
  let temp2 := sigma0 + majority
  #v[temp1 + temp2, a, b, c, d + temp1, e, f, g]

private def scheduleStep (words : Vector UInt32 16) : Vector UInt32 16 :=
  let a := words[1]
  let b := words[14]
  let sigma0 := rotateRight a 7 ^^^ rotateRight a 18 ^^^ (a >>> 3)
  let sigma1 := rotateRight b 17 ^^^ rotateRight b 19 ^^^ (b >>> 10)
  Vector.ofFn fun i =>
    if h : i.val + 1 < 16 then words[i.val + 1] else words[0] + sigma0 + words[9] + sigma1

private def compress (state : HashState) (bytes : Vector UInt8 64) : HashState :=
  let words : Vector UInt32 16 := Vector.ofFn fun i =>
    let j := i.val * 4
    have hj : j + 3 < 64 := by have := i.isLt; dsimp [j]; omega
    (bytes[j].toUInt32 <<< 24) ||| (bytes[j + 1].toUInt32 <<< 16) |||
      (bytes[j + 2].toUInt32 <<< 8) ||| bytes[j + 3].toUInt32
  let (result, _) := roundConstants.toList.foldl
    (fun (state, words) k => (hashRound state k words[0], scheduleStep words)) (state, words)
  Vector.ofFn fun i => state[i] + result[i]

private def initial : HashState :=
  #v[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c,
     0x1f83d9ab, 0x5be0cd19]

/-- Number of 64-byte blocks needed for the message, a marker byte, and eight length bytes. -/
def blockCount (messageSize : Nat) : Nat :=
  (messageSize + 8) / 64 + 1

/-- Byte offset at which the eight-byte big-endian bit length starts. -/
def lengthOffset (messageSize : Nat) : Nat :=
  blockCount messageSize * 64 - 8

theorem marker_lt_lengthOffset (messageSize : Nat) : messageSize < lengthOffset messageSize := by
  unfold lengthOffset blockCount
  omega

theorem lengthOffset_add_eight (messageSize : Nat) :
    lengthOffset messageSize + 8 = blockCount messageSize * 64 := by
  unfold lengthOffset blockCount
  omega

theorem padding_minimal (messageSize blocks : Nat)
    (fits : messageSize + 9 ≤ blocks * 64) : blockCount messageSize ≤ blocks := by
  unfold blockCount
  omega

/-- The padded message is accessed directly when assembling blocks. The length field
is the low 64 bits of the bit length, so this agrees with FIPS 180-4 on its input
domain of messages shorter than 2^64 bits. -/
def paddedByte (message : ByteArray) (i : Fin (blockCount message.size * 64)) : UInt8 :=
  if h : i.val < message.size then message[i.val]
  else if i.val = message.size then 0x80
  else if i.val < lengthOffset message.size then 0
  else UInt8.ofNat ((message.size * 8) / 256 ^ (7 - (i.val - lengthOffset message.size)))

theorem paddedByte_message (message : ByteArray) (i : Fin (blockCount message.size * 64))
    (h : i.val < message.size) : paddedByte message i = message[i.val] := by
  simp [paddedByte, h]

theorem paddedByte_marker (message : ByteArray) (i : Fin (blockCount message.size * 64))
    (h : i.val = message.size) : paddedByte message i = 0x80 := by
  simp [paddedByte, h]

theorem paddedByte_zero (message : ByteArray) (i : Fin (blockCount message.size * 64))
    (afterMarker : message.size < i.val) (beforeLength : i.val < lengthOffset message.size) :
    paddedByte message i = 0 := by
  have h₁ : ¬ i.val < message.size := by omega
  have h₂ : i.val ≠ message.size := by omega
  simp [paddedByte, h₁, h₂, beforeLength]

theorem paddedByte_length (message : ByteArray) (i : Fin (blockCount message.size * 64))
    (h : lengthOffset message.size ≤ i.val) :
    paddedByte message i =
      UInt8.ofNat ((message.size * 8) / 256 ^ (7 - (i.val - lengthOffset message.size))) := by
  have marker := marker_lt_lengthOffset message.size
  have h₁ : ¬ i.val < message.size := by omega
  have h₂ : i.val ≠ message.size := by omega
  simp [paddedByte, h₁, h₂, Nat.not_lt_of_ge h]

private def block (message : ByteArray) (index : Fin (blockCount message.size)) : Vector UInt8 64 :=
  Vector.ofFn fun i =>
    paddedByte message ⟨index.val * 64 + i.val, by have := index.isLt; have := i.isLt; omega⟩

/-- A SHA-256 digest in big-endian byte order, with its width in the type. -/
def digestVector (message : ByteArray) : Vector UInt8 32 :=
  let result := Fin.foldl (blockCount message.size)
    (fun state index => compress state (block message index)) initial
  Vector.ofFn fun i =>
    have hi : i.val / 4 < 8 := by have := i.isLt; omega
    (result[i.val / 4] >>> UInt32.ofNat (8 * (3 - i.val % 4))).toUInt8

/-- The SHA-256 digest of a byte string. -/
def digest (message : ByteArray) : ByteArray :=
  ⟨(digestVector message).toArray⟩

@[simp] theorem digest_size (message : ByteArray) : (digest message).size = 32 := by
  exact (digestVector message).size_toArray

end SorobanLean.Host.Sha256
