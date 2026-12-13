import SorobanLean.SDK.StructCodec

namespace StructCodecTests
open SorobanLean.Host SorobanLean.SDK.StorageCodecs

@[local simp] theorem symbol_beq (a b : ByteArray) :
    (RuntimeVal.symbol a == RuntimeVal.symbol b) = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  simp

def optional := ValCodec.sdkOption ValCodec.u32 (by intro x; simp [ValCodec.u32, ValCodec.mkOfRoundtrip])

def fields := StructFields.field "amount" ValCodec.u32
  (.field "limit" optional (.field "live" ValCodec.bool .empty))

def record := fields.codec (by decide)
def nested := (StructFields.field "inner" record .empty).codec (by decide)

local macro "unpack_record" : tactic => `(tactic|
  simp +decide [record, fields, StructFields.codec, ValCodec.mkOfRoundtrip,
    StructFields.decode, StructFields.read, List.lookup, optional, ValCodec.sdkOption,
    ValCodec.u32, ValCodec.bool, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map])

example (x : UInt32 × Option UInt32 × Bool × Unit) :
    nested.decode (nested.encode (x, ())) = .ok (x, ()) := nested.roundtrip _

example (x : UInt32) : optional.encode (some x) = .u32 x.toBitVec := rfl
example : optional.encode none = .void := rfl

example : record.decode (.map [(.symbol "amount".toUTF8, .u32 42),
    (.symbol "extra".toUTF8, .bool false), (.symbol "live".toUTF8, .bool true)]) =
    .ok (42, none, true, ()) := by
  unpack_record

example : record.decode (.map [(.symbol "amount".toUTF8, .u32 42)]) =
    .error HostError.unexpectedType := by
  unpack_record

example : record.decode (.map [(.symbol "amount".toUTF8, .u32 42),
    (.symbol "limit".toUTF8, .bool false), (.symbol "live".toUTF8, .bool true)]) =
    .error HostError.unexpectedType := by
  unpack_record

example : record.decode (.vector []) = .error HostError.unexpectedType := rfl

end StructCodecTests
#assert_module_standard_axioms
