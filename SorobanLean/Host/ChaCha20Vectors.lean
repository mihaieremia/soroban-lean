import SorobanLean.Host.ChaCha20

namespace SorobanLean.Host.ChaCha20

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def ascendingKey : Seed := Vector.ofFn fun i => UInt8.ofNat i.val

private def mixed : Rng :=
  { fromSeed ascendingKey with stream := 0x0123456789abcdef }

theorem rust_zero_block :
    (block (Vector.replicate 32 0) 0 0).toList =
      [0xade0b876, 0x903df1a0, 0xe56a5d40, 0x28bd8653,
       0xb819d2bd, 0x1aed8da0, 0xccef36a8, 0xc70d778b,
       0x7c5941da, 0x8d485751, 0x3fe02477, 0x374ad8b8,
       0xf4b8436a, 0x1ca11815, 0x69b687c3, 0x8665eeb2] := by decide

theorem rust_mixed_draws :
    let start := (fillBytes mixed (62 * 4)).2
    let (shortDraw, afterPartial) := fillBytes start 1
    let (wide, afterWide) := nextU64 afterPartial
    let (bytes, afterBytes) := fillBytes afterWide 9
    shortDraw = [0x4a] ∧ afterPartial.wordPos.val = 63 ∧
    wide = 0xbb7a5c1360e5c4ed ∧ afterWide.wordPos.val = 65 ∧
    bytes = [0xd5, 0x1a, 0xbf, 0xc7, 0xf0, 0xa0, 0x83, 0x7e, 0x75] ∧
    afterBytes.wordPos.val = 68 := by decide

theorem rust_wrapping_draw :
    let (bytes, after) := fillBytes (seek mixed (2 ^ 68 - 1)) 5
    bytes = [0x9b, 0x41, 0x24, 0x66, 0x2e] ∧ after.wordPos.val = 1 := by decide

theorem rust_large_counter_draw :
    let (bytes, after) := fillBytes (seek mixed ((2 ^ 32 + 7) * 16 + 5)) 4
    bytes = [0x6d, 0xcd, 0xf9, 0xc5] ∧ after.wordPos.val = 68719476854 := by decide

end SorobanLean.Host.ChaCha20
