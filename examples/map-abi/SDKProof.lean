import SorobanLean

open SorobanLean.Host (RuntimeVal)
open SorobanLean.SDK

private def decodeKey : RuntimeVal → Except Unit (BitVec 32)
  | .u32 value => .ok value
  | _ => .error ()

private def decodeAmount : RuntimeVal → Except Unit (BitVec 256)
  | .int256 .unsigned value => .ok value
  | _ => .error ()

private def largeAmount : BitVec 256 := BitVec.ofNat 256 (2^192 + 22)

private def mixedEntries : List (RuntimeVal × RuntimeVal) :=
  [(.bool false, .int256 .unsigned 99), (.u32 1, .int256 .signed 7),
    (.u32 2, .int256 .unsigned largeAmount)]

example : Map.try_from_val (.vector []) = .error () := rfl

example : Vector.try_get decodeKey (Map.keys mixedEntries) 1 = .ok (.ok (some 1)) := rfl

example : Vector.try_get decodeAmount (Map.values mixedEntries) 1 = .ok (.error ()) := rfl

/-- Wrapping the map succeeds. Iteration reports a mismatched key and a
    mismatched value at their respective positions and also yields the U256. -/
example : (show Map.Result Unit _ from do
    match Map.try_from_val (.map mixedEntries) with
    | .error () => throw Map.Error.conversionPanic
    | .ok entries =>
      let iter ← Map.try_iter entries
      let (first, iter) ← iter.next decodeKey decodeAmount
      let (last, iter) ← iter.next_back decodeKey decodeAmount
      let (middle, iter) ← iter.next_back decodeKey decodeAmount
      let (endItem, _) ← iter.next decodeKey decodeAmount
      pure (first, last, middle, endItem)) =
    .ok (some (.error ()), some (.ok (2, largeAmount)), some (.error ()), none) := rfl

private def compareEntries (a b : RuntimeVal) : Except Unit Ordering :=
  .ok (SorobanLean.Host.ValueOrder.compareValues a b)

#guard
  match (do
    let updated ← Map.set compareEntries mixedEntries (.u32 1) (.int256 .unsigned largeAmount)
    Map.try_get compareEntries decodeAmount updated (.u32 1)) with
  | .ok (.ok (some amount)) => amount == largeAmount
  | _ => false
