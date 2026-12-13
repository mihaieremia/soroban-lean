import SorobanLean.Host.GuestAbi
open SorobanLean.Host GuestAbi Value

namespace GuestAbiTests

def sample : RuntimeVal := .bytes ⟨#[1,2,3]⟩
def frame : Frame := ⟨[.u64 3, sample], [packFields 3 0 72]⟩
def empty : Frame := {}

example : admit frame 72 = .ok sample := by rfl
example : admit frame 73 = .error .invalidValue := by rfl
example : admit frame (packFields 1 0 72) = .error .invalidValue := by rfl
example : admit frame (packFields 2 0 72) = .error .invalidValue := by rfl
example : admit frame (packFields 0 1 72) = .error .invalidValue := by rfl
example : check frame (packFields 1 0 72) = .error .invalidValue := by rfl
example : check frame (packFields 0 0 72) = .error (.hostError 4 7) := by rfl
example : exportVal frame 72 = .error (.hostError 2 7) := by rfl
example : exportVal frame (packFields 3 0 72) =
    .ok (packFields 2 0 72, {frame with relative := [packFields 3 0 72, packFields 3 0 72]}) := by rfl
example : admit empty (packFields 17 1 4) = .error .invalidValue := by rfl
example : admit empty (packFields 4294967295 0 3) = .ok (.error ⟨0,4294967295⟩) := by rfl
example : admit empty (packFields 10 1 3) = .error .invalidValue := by rfl
example : admit empty (packFields 9 9 3) = .ok (.error ⟨9,9⟩) := by rfl
example : admit empty (packFields 9 10 3) = .error .invalidValue := by rfl
example : admit empty (pack 1 2) = .error .invalidValue := by rfl
example : admit empty (pack 38 14) = .ok (.symbol "a".toUTF8) := by rfl
example : admit empty (pack (2^54) 14) = .error .invalidValue := by rfl
example : admit empty (pack (-1) 7) = .ok (.i64 (-1)) := by rfl
example : admit empty (pack (-1) 11) = .ok (.int128 .signed (-1)) := by rfl
example : admit empty (pack (-1) 13) = .ok (.int256 .signed (-1)) := by rfl
example : admit empty (pack (-1) 6) = .ok (.u64 (2^56 - 1)) := by rfl
example : admit empty (pack 0 80) = .error .invalidValue := by rfl

-- Memory translates object handles before checking the selected absolute word.
example : vecNew frame (LinearMemory.encode [packFields 0 1 72, fromU32 9]) 0 2 =
    .ok (.vector [sample,.u32 9]) := by rfl

def mixed : List RuntimeVal :=
  [.bool false, .bool true, .void, .u32 39, .i32 (-1), .error ⟨4,6⟩,
   .u64 3, .i64 (-4), .timepoint 1, .duration 2, .int128 .unsigned 9, .int128 .signed (-2),
   .int256 .unsigned 456, .int256 .signed (-1), sample, .string "ok".toUTF8,
   .symbol "ABC".toUTF8, .vector [sample], .map [(.u32 3,.void)], .address 0,
   .contractAddress 4, .muxedAccount 5 6, .muxedContract 3 1, .executableTag "v1".toUTF8]

#guard match encodeVec frame mixed with
  | .error _ => false
  | .ok (ws, f) =>
    f.objects.length == 20 && f.relative.length == 19 &&
    (vecNew f (42 :: LinearMemory.encode ws ++ [23]) 1 mixed.length.toUInt32).toOption ==
      some (.vector mixed)

example : admitArgs frame ["BytesObject", "U32Val", "StorageType", "ContractTtlExtension"]
    [72, fromU32 12, 1, 2] =
    .ok [.val sample, .val (.u32 12), .storage .persistent, .ttl .code] := by rfl
example : admitArgs frame ["Val"] [] = .error .invalidValue := by rfl
example : admitArgs frame [] [fromVoid] = .error .invalidValue := by rfl
example : admitArg frame "StorageType" 3 = .error .invalidValue := by rfl
example : admitArg frame "i64" (-1) = .ok (.signed (-1)) := by rfl
example : admitArg frame "u64" (-1) = .ok (.unsigned 18446744073709551615) := by rfl
example : admitArg frame "U64Val" (pack 3 6) = .ok (.val (.u64 3)) := by rfl
example : admitArg frame "U64Object" (pack 3 6) = .error .invalidValue := by rfl
example : admitArg frame "Unknown" 72 = .error .invalidValue := by rfl
example : exportResult frame "BytesObject" (packFields 3 0 72) =
    .ok (packFields 2 0 72, {frame with relative := [packFields 3 0 72, packFields 3 0 72]}) := by rfl
example : exportResult frame "StringObject" (packFields 3 0 72) = .error .invalidValue := by rfl
example : exportResult frame "u64" 72 = .ok (72, frame) := by rfl

#guard ["U64Object", "I64Object", "TimepointObject", "DurationObject", "U128Object",
  "I128Object", "U256Object", "I256Object", "BytesObject", "StringObject",
  "SymbolObject", "VecObject", "MapObject", "AddressObject", "MuxedAddressObject",
  "ExecutableTagObject"].zipIdx.all fun (t, i) =>
    (List.range 256).all fun j => accepts t (BitVec.ofNat 8 j) == (j == i + 64)

end GuestAbiTests
#assert_module_standard_axioms
