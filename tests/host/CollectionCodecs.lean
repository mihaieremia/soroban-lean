import SorobanLean.SDK.CollectionProjection
import SorobanLean.SDK.StructCodec
import SorobanLean.SDK.EnumCodec

namespace CollectionCodecTests
open SorobanLean.Host SorobanLean.SDK SorobanLean.SDK.StorageCodecs

def position := (StructFields.field "amount" ValCodec.i128Bits
  (.field "epoch" ValCodec.u32 .empty)).codec (by decide)
def optional := ValCodec.sdkOption position (fun x => by
  change RuntimeVal.map _ ≠ RuntimeVal.void
  simp)

inductive DataKey where | position | total

def tags : VariantTags DataKey where
  name
    | .position => "Position"
    | .total => "Total"
  parse b :=
    if b == "Position".toUTF8 then some .position
    else if b == "Total".toUTF8 then some .total
    else none
  roundtrip i := by cases i <;> rfl

def Args : DataKey → Type
  | .position => StellarAsset.Address
  | .total => Unit

def codec := ValCodec.taggedEnum (args := Args) tags
  (fun | .position => .one ValCodec.address | .total => .empty)

def quantities := ValCodec.sdkMap ValCodec.address ValCodec.i128Bits
def positions := ValCodec.sdkMap ValCodec.address position
def history := ValCodec.sdkMap ValCodec.address (ValCodec.list position)
def nested := ValCodec.sdkMap ValCodec.address (ValCodec.sdkMap ValCodec.symbol position)
def snapshots := ValCodec.list positions
def optionalPositions := ValCodec.sdkMap codec optional

example (xs) : quantities.decode (quantities.encode xs) = .ok xs := quantities.roundtrip _
example (xs) : positions.decode (positions.encode xs) = .ok xs := positions.roundtrip _
example (xs) : history.decode (history.encode xs) = .ok xs := history.roundtrip _
example (xs) : nested.decode (nested.encode xs) = .ok xs := nested.roundtrip _
example (xs) : snapshots.decode (snapshots.encode xs) = .ok xs := snapshots.roundtrip _
example (xs) : optionalPositions.decode (optionalPositions.encode xs) = .ok xs :=
  optionalPositions.roundtrip _

def numeric := ValCodec.sdkMap ValCodec.u32 ValCodec.bool
def valid : OrderedMap ValCodec.u32 Bool := ⟨[(1, true), (2, false)], by
  simp [OrderedMap.Valid, ValCodec.u32, ValCodec.mkOfRoundtrip, ValueOrder.compareValues]
  <;> decide⟩

example : numeric.encode valid = .map [(.u32 1, .bool true), (.u32 2, .bool false)] := rfl
example : numeric.decode (.map [(.u32 1, .bool true), (.u32 2, .bool false)]) = .ok valid :=
  numeric.roundtrip valid

def rejected (raw : RuntimeVal) : Bool := (numeric.decode raw).toOption.isNone
#guard rejected (.map [(.u32 2, .bool false), (.u32 1, .bool true)])
#guard rejected (.map [(.u32 1, .bool false), (.u32 1, .bool true)])
#guard rejected (.map [(.u64 1, .bool false)])
#guard rejected (.map [(.u32 1, .u32 2)])
#guard rejected (.vector [])
#guard !rejected (.map [])
#guard !rejected (.map [(.u32 1, .bool false)])
-- Lazy outer conversion succeeds despite a malformed value.
example : Map.try_from_val (.map [(.u32 1, .u32 2)]) = .ok [(.u32 1, .u32 2)] := rfl

example (xs : OrderedMap ValCodec.address (OrderedMap ValCodec.symbol _)) :
    NestedPreservation.Represents
      (OrderedMap.nestedSchema ValCodec.symbol position ValCodec.address)
      (OrderedMap.entries ValCodec.address (ValCodec.sdkMap ValCodec.symbol position) xs)
      (fun p => (xs.val.lookup p.1).bind (fun ys => ys.val.lookup p.2)) :=
  OrderedMap.nested_represents ValCodec.symbol position ValCodec.address xs

end CollectionCodecTests
#assert_module_standard_axioms
