import SorobanLean

open SorobanLean.Host (RuntimeVal)
open SorobanLean.SDK.Vector

private def decodeU32 : RuntimeVal → Except Unit (BitVec 32)
  | .u32 value => .ok value
  | _ => .error ()

example : try_from_val (.bool false) = .error () := rfl

/-- A nested vector can contain a mismatched element. The iterator yields that
    error when it reaches the element and can still read from the other end. -/
example : (show Result _ from do
    let row ← try_get_unchecked try_from_val [.vector [.bool false, .u32 21, .u32 34]] 0
    match row with
    | .error () => throw Error.conversionPanic
    | .ok values =>
      let iter ← try_iter values
      let (last, iter) ← iter.next_back decodeU32
      let (first, iter) ← iter.next decodeU32
      let (middle, iter) ← iter.next_back decodeU32
      let (exhausted, iter) ← iter.next decodeU32
      pure (last, first, middle, exhausted, iter.len)) =
      .ok (some (.ok 34), some (.error ()), some (.ok 21), none, 0) := rfl
