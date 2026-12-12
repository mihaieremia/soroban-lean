import SorobanLean.SDK.Environment

namespace EnvironmentTests
open SorobanLean.SDK SorobanLean.SDK.Environment SorobanLean.SDK.StorageCodecs

example (bytes : ByteArray) (s : SorobanLean.Host.Prng.State) :
    (Frame.mk bytes s).gen_range (.included 1) (.excluded 0) 99 = .error .boundOverflow := rfl
example (frame : Frame) :
    frame.gen_range (.excluded 18446744073709551615) .unbounded 99 = .error .boundOverflow := rfl
example (frame : Frame) :
    frame.gen_range (.included 7) (.excluded 7) 99 = .error (.host .invalidValue) := rfl
example (frame : Frame) : frame.gen_u64 0 = .ok none := rfl
example (frame : Frame) : frame.seed ByteArray.empty = .error (.hostError 8 9) := by rfl

example (i : Int64) (n : UInt64) :
    i128Pieces.decode (i128Pieces.encode (i, n)) = .ok (i, n) := i128Pieces.roundtrip _
example (n : UInt64) : u64Object.decode (.u64 n.toBitVec) =
    .ok (SorobanLean.Host.ScalarObjects.obj_from_u64 n) := rfl

example (n : UInt32) :
    from_xdr ValCodec.u32 1 (to_xdr ValCodec.u32 n) = .ok n := u32_from_xdr n 0

def check : Bool := Id.run do
  let frame : Frame := ⟨"1234567890".toUTF8, ⟨Vector.replicate 32 0, 0⟩⟩
  let .ok small := Symbol.new "a_1" | return false
  let .ok large := Symbol.new "0123456789" | return false
  let .ok short := Symbol.to_bytes small | return false
  let .ok long := Symbol.to_bytes large | return false
  if short != "a_1".toUTF8 || long != "0123456789".toUTF8 then return false
  let .error _ := Symbol.new "a-b" | return false
  let .ok init := frame.seed ⟨Array.replicate 32 7⟩ | return false
  let (bytes, draw) := init.gen_bytesN 5
  if bytes.bytes.data != #[161,244,59,199,41] then return false
  let .ok copied := draw.copy_into_slice bytes.bytes 4 5 | return false
  let .ok back := copied.bytes_from_slice 4 5 | return false
  if back != bytes.bytes then return false
  let .ok name := copied.symbol_from_slice 0 4 | return false
  if name != .symbol "1234".toUTF8 then return false
  let .ok txt := copied.string_from_slice 4 5 | return false
  if txt != Bytes.to_string back then return false
  let .ok (some (n, next)) := copied.gen_range (.included 2) (.excluded 10000000000000000001) 64
    | return false
  if n != 7890139126225715761 then return false
  let some (xs, _) := next.shuffle (List.range 12).toArray 64 | return false
  return xs == #[7,0,10,4,3,5,8,1,9,2,6,11]

#guard check
end EnvironmentTests
#assert_module_standard_axioms
