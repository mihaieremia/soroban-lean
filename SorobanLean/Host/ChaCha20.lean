import Std

namespace SorobanLean.Host.ChaCha20

abbrev Seed := Vector UInt8 32

private def rotateLeft (x : UInt32) (bits : UInt32) : UInt32 :=
  (x <<< bits) ||| (x >>> (32 - bits))

/-- ChaCha's add, XOR, and rotate operation on four 32-bit words. -/
def quarterRound (a b c d : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a := a + b
  let d := rotateLeft (d ^^^ a) 16
  let c := c + d
  let b := rotateLeft (b ^^^ c) 12
  let a := a + b
  let d := rotateLeft (d ^^^ a) 8
  let c := c + d
  let b := rotateLeft (b ^^^ c) 7
  (a, b, c, d)

private def applyQuarter (state : Vector UInt32 16) (a b c d : Fin 16) :
    Vector UInt32 16 :=
  let (wa, wb, wc, wd) := quarterRound state[a] state[b] state[c] state[d]
  (((state.set a wa).set b wb).set c wc).set d wd

private def doubleRound (state : Vector UInt32 16) : Vector UInt32 16 :=
  let state := applyQuarter state 0 4 8 12
  let state := applyQuarter state 1 5 9 13
  let state := applyQuarter state 2 6 10 14
  let state := applyQuarter state 3 7 11 15
  let state := applyQuarter state 0 5 10 15
  let state := applyQuarter state 1 6 11 12
  let state := applyQuarter state 2 7 8 13
  applyQuarter state 3 4 9 14

private def leWord (a b c d : UInt8) : UInt32 :=
  a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)

/-- Original 64-bit-counter, 64-bit-stream ChaCha20 layout used by rand_chacha 0.3.1. -/
def block (key : Seed) (counter stream : UInt64) : Vector UInt32 16 :=
  let initial : Vector UInt32 16 :=
    #v[0x61707865, 0x3320646e, 0x79622d32, 0x6b206574,
       leWord key[0] key[1] key[2] key[3],
       leWord key[4] key[5] key[6] key[7],
       leWord key[8] key[9] key[10] key[11],
       leWord key[12] key[13] key[14] key[15],
       leWord key[16] key[17] key[18] key[19],
       leWord key[20] key[21] key[22] key[23],
       leWord key[24] key[25] key[26] key[27],
       leWord key[28] key[29] key[30] key[31],
       counter.toUInt32, (counter >>> 32).toUInt32,
       stream.toUInt32, (stream >>> 32).toUInt32]
  let mixed := (List.range 10).foldl (fun state _ => doubleRound state) initial
  Vector.ofFn fun i => initial[i] + mixed[i]

def wordPeriod : Nat := 2 ^ 68

/-- Observable key, stream number, and 32-bit word position, independent of SIMD buffering. -/
structure Rng where
  key : Seed
  stream : UInt64
  wordPos : Fin wordPeriod
  deriving DecidableEq

def fromSeed (key : Seed) : Rng :=
  { key, stream := 0, wordPos := ⟨0, by decide⟩ }

def seek (rng : Rng) (wordPos : Nat) : Rng :=
  { rng with wordPos := ⟨wordPos % wordPeriod, Nat.mod_lt _ (by decide)⟩ }

def wordAt (rng : Rng) (position : Nat) : UInt32 :=
  let words := block rng.key (UInt64.ofNat (position / 16)) rng.stream
  words[position % 16]'(Nat.mod_lt _ (by decide))

def nextU32 (rng : Rng) : UInt32 × Rng :=
  (wordAt rng rng.wordPos.val, seek rng (rng.wordPos.val + 1))

def nextU64 (rng : Rng) : UInt64 × Rng :=
  let pos := rng.wordPos.val
  let lo := (wordAt rng pos).toUInt64
  let hi := (wordAt rng (pos + 1)).toUInt64
  (lo ||| (hi <<< 32), seek rng (pos + 2))

private def wordBytes (word : UInt32) : List UInt8 :=
  [word.toUInt8, (word >>> 8).toUInt8, (word >>> 16).toUInt8, (word >>> 24).toUInt8]

def fillWordCount (size : Nat) : Nat := (size + 3) / 4

/-- rand_core 0.6.4 consumes a full final word even for a partial byte request. -/
def fillBytes (rng : Rng) (size : Nat) : List UInt8 × Rng :=
  let pos := rng.wordPos.val
  let wordCount := fillWordCount size
  let words := (List.range wordCount).flatMap fun offset => wordBytes (wordAt rng (pos + offset))
  (words.take size, seek rng (pos + wordCount))

@[simp] theorem fromSeed_wordPos (key : Seed) : (fromSeed key).wordPos.val = 0 := rfl

@[simp] theorem nextU32_wordPos (rng : Rng) :
    (nextU32 rng).2.wordPos.val = (rng.wordPos.val + 1) % wordPeriod := rfl

@[simp] theorem nextU64_wordPos (rng : Rng) :
    (nextU64 rng).2.wordPos.val = (rng.wordPos.val + 2) % wordPeriod := rfl

@[simp] theorem fillBytes_wordPos (rng : Rng) (size : Nat) :
    (fillBytes rng size).2.wordPos.val = (rng.wordPos.val + (size + 3) / 4) % wordPeriod := rfl

@[simp] theorem fillBytes_zero (rng : Rng) : fillBytes rng 0 = ([], rng) := by
  rcases rng with ⟨key, stream, ⟨pos, hpos⟩⟩
  simp [fillBytes, fillWordCount, seek, Nat.mod_eq_of_lt hpos]

private theorem length_wordBytes_flatMap (rng : Rng) (pos : Nat) (offsets : List Nat) :
    (offsets.flatMap (fun offset => wordBytes (wordAt rng (pos + offset)))).length =
      4 * offsets.length := by
  induction offsets with
  | nil => rfl
  | cons head tail ih => simp [wordBytes, Nat.mul_succ, Nat.add_comm, ← ih] <;> omega

@[simp] theorem fillBytes_length (rng : Rng) (size : Nat) : (fillBytes rng size).1.length = size := by
  simp only [fillBytes, List.length_take, length_wordBytes_flatMap, List.length_range, fillWordCount]
  omega

/-- The child consumes eight words from its parent and starts with the raw draw as its key. -/
def derive (rng : Rng) : Rng × Rng :=
  let result := fillBytes rng 32
  let key : Seed := result.1.toArray.toVector.cast (by simp [result])
  (fromSeed key, result.2)

@[simp] theorem derive_child_wordPos (rng : Rng) : (derive rng).1.wordPos.val = 0 := rfl

@[simp] theorem derive_parent_wordPos (rng : Rng) :
    (derive rng).2.wordPos.val = (rng.wordPos.val + 8) % wordPeriod := rfl

end SorobanLean.Host.ChaCha20
