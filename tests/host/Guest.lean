import SorobanLean.Host.Guest
import SorobanLean.Host.ScValDecode
open SorobanLean.Host Guest
namespace GuestTests

def sample : ByteArray := ⟨#[1,2,3,4]⟩
def a := "a".toUTF8
def b := "b".toUTF8

-- The failure cases include a bad second descriptor following an exact match.
def descriptor : ByteArray := ⟨#[8,0,0,0,1,0,0,0,97]⟩
example : symbolIndex descriptor a 0 1 = .ok 0 := by rfl
example : symbolIndex descriptor a 0 2 = .error (.hostError 1 1) := by rfl
example : copyFrom sample sample 6 1 2 = .ok ⟨#[1,2,3,4,0,0,2,3]⟩ := by rfl
example : copyTo sample sample 0 3 2 = .error (.hostError 1 1) := by rfl
example : copyTo sample sample 4 0 1 = .error (.hostError 4 1) := by rfl
example : copyTo sample sample 4294967295 0 1 = .error (.hostError 8 0) := by rfl
example : symbolNew sample 0 1 = .error (.hostError 8 2) := by rfl
example : makeFields true [a,a] [.void,.u32 2] = .error (.hostError 4 2) := by rfl
#guard (makeFields true [a,b] [.void,.u32 2]).toOption == some [(b,.u32 2)]
example : unpackFields true [(b,.u32 2)] [a,b] = .ok [.void,.u32 2] := by rfl
example : unpackFields false [(b,.u32 2)] [a,b] = .error (.hostError 4 9) := by rfl
example : denseNew descriptor 0 0 1 Except.ok (fun _ => .ok (.u32 9)) =
    .ok [(a,.u32 9)] := by rfl
example : denseUnpack descriptor 64 0 1 [] (fun _ => .ok 0) = .error (.hostError 4 9) := by rfl
example : readSlice descriptor 4294967295 = .error (.hostError 1 1) := by rfl
#guard (sparseUnpack descriptor 0 0 1 [] (fun v => if v = .void then .ok 1 else .error .internalError)).toOption ==
    some [1,0,0,0,0,0,0,0,97]
example : vecUnpack [] 0 1 [] (fun _ => .ok 0) = .error (.hostError 4 9) := by rfl
example : failWithError ⟨0,3⟩ = .error (.contractError 3) := by rfl
example : failWithError ⟨1,3⟩ = .error (.hostError 2 8) := by rfl

def sequence : RuntimeVal := .vector [.u32 17, .u32 3]
def checkDecode (n : Nat) (bytes : ByteArray) (expected : Except XdrReader.Error RuntimeVal) : Bool :=
  match ScValDecode.decode n bytes, expected with
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _, _ => false

#guard checkDecode 2 (ScValEncode.encode sequence) (.ok sequence)
#guard checkDecode 1 (ScValEncode.encode sequence) (.error .exceededLimit)
#guard checkDecode 1 (ScValEncode.encode .void ++ sample) (.error .invalidInput)
#guard checkDecode 1 ⟨#[0,0,0,13,0,0,0,1,32,1,0,0]⟩ (.error .invalidInput)
#guard checkDecode 2 (ScValEncode.encode (.map [(.u32 4,.void),(.u32 3,.void)])) (.error .invalidInput)

-- Cover each RuntimeVal constructor, including both signedness choices,
-- several opaque padding lengths, and nested values at the depth limit.
def values : List RuntimeVal := [
  .bool true, .bool false, .void, .error ⟨0, 4294967295⟩, .error ⟨9,9⟩,
  .u32 4294967295, .i32 (-1), .u64 0, .i64 (-2), .timepoint 1, .duration 2,
  .int128 .unsigned 23, .int128 .signed (-1), .int256 .unsigned 5, .int256 .signed (-17),
  .bytes sample, .string ⟨#[255,0,128]⟩, .symbol a, .executableTag "v1".toUTF8,
  .vector [], .map [(.symbol a, sequence), (.symbol b, .map [])],
  .address 3, .contractAddress 4, .muxedAccount 5 6, .muxedContract 7 8]

#guard values.all fun value => checkDecode 3 (ScValEncode.encode value) (.ok value)
#guard checkDecode 2 (ScValEncode.encode (.map [(.u32 4,.void),(.u32 4,.void)])) (.error .invalidInput)
#guard checkDecode 1 (ScValEncode.encode (.symbol ".".toUTF8)) (.error .invalidInput)
#guard checkDecode 1 (ScValEncode.encode (.error ⟨9,10⟩)) (.error .invalidInput)

end GuestTests
#assert_module_standard_axioms
