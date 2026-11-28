import SorobanLean.Host.PrngSampling

namespace SorobanLean.Host.PrngSampling

private def rustSampling : Except Error (List (UInt64 × Nat) × Array UInt32 × Nat) := do
  let start := ChaCha20.fromSeed (Vector.replicate 32 0)
  let (single, afterSingle) ← inclusive 1 start 12 12
  let (full, afterFull) ← inclusive 1 afterSingle 0 0xffffffffffffffff
  let (wide, afterWide) ← inclusive 3 afterFull 11 (2 ^ 63 + 12)
  let (small, afterSmall) ← inclusive 1 afterWide 17 40
  let (shuffled, afterShuffle) ← shuffle 16 afterSmall #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  return ([(single, afterSingle.wordPos.val), (full, afterFull.wordPos.val),
    (wide, afterWide.wordPos.val), (small, afterSmall.wordPos.val)],
    shuffled, afterShuffle.wordPos.val)

#guard match rustSampling with
  | .error _ => false
  | .ok (draws, shuffled, pos) =>
    draws == [(0xc, 2), (0x28bd8653e56a5d40, 4), (0x46a42ba8be2ca0f9, 10), (0x16, 12)] &&
    shuffled == #[5, 6, 8, 0, 2, 4, 7, 3, 1, 9] && pos == 23

#guard match inclusive 2 (ChaCha20.seek (ChaCha20.fromSeed (Vector.replicate 32 0)) 4)
    11 (2 ^ 63 + 12) with
  | .error .exhausted => true
  | _ => false

end SorobanLean.Host.PrngSampling
