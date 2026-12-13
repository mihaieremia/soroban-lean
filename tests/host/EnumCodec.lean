import SorobanLean.SDK.EnumCodec

namespace EnumCodecTests
open SorobanLean.Host SorobanLean.SDK.StorageCodecs

inductive Tag where
  | start | save | pair

def tags : VariantTags Tag where
  name
    | .start => "Start"
    | .save => "Save"
    | .pair => "Pair"
  parse b :=
    if b == "Start".toUTF8 then some .start
    else if b == "Save".toUTF8 then some .save
    else if b == "Pair".toUTF8 then some .pair
    else none
  roundtrip i := by cases i <;> rfl

def Args : Tag → Type
  | .start => Unit
  | .save => UInt32
  | .pair => UInt32 × UInt64

def payload : ∀ i, VariantArgs (Args i)
  | .start => .empty
  | .save => .one ValCodec.u32
  | .pair => .cons ValCodec.u32 (.one ValCodec.u64)

def codec : ValCodec (Sigma Args) := ValCodec.taggedEnum tags payload

example (x : Sigma Args) : codec.decode (codec.encode x) = .ok x := codec.roundtrip x
example : Function.Injective codec.encode := codec.injective
example (n : UInt32) (m : UInt64) :
    codec.encode ⟨.pair, (n, m)⟩ =
      .vector [.symbol "Pair".toUTF8, .u32 n.toBitVec, .u64 m.toBitVec] := rfl
example : codec.encode ⟨.start, ()⟩ = .vector [.symbol "Start".toUTF8] := rfl

def rejected (v : RuntimeVal) : Bool := (codec.decode v).toOption.isNone
#guard rejected (.vector [.symbol "Unknown".toUTF8])
#guard rejected (.vector [.symbol "Start".toUTF8, .u32 2])
#guard rejected (.vector [.symbol "Save".toUTF8, .bool true])
#guard rejected (.vector [.symbol "Pair".toUTF8, .u32 2])
#guard rejected (.vector [.symbol "Pair".toUTF8, .u64 2, .u32 1])
#guard rejected (.vector [.u32 1])
#guard rejected .void
#guard !rejected (.vector [.symbol "Save".toUTF8, .u32 9])

end EnumCodecTests
#assert_module_standard_axioms
