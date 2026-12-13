import SorobanLean.Host.Refinement

namespace RefinementTests
open SorobanLean.Host GuestAbi Value Refinement

-- Composition through a fresh VM-relative handle, including all error cases.
example {f g : Frame} {w : Word} {b : ByteArray} (op : Op (BitVec 32))
    (ok : box f (.bytes b) = .ok (w, g)) :
    call g w (words op) =
      match reference b.data.toList op with
      | .error e => .ok (.error e)
      | .ok value => (encode g value).map Except.ok :=
  call_refines (box_readBytes ok) op

def sample : ByteArray := ⟨#[32, 0, 255]⟩

-- Reuse an exported byte object across three invocations, then verify both
-- the original and the modified handles still resolve to their own values.
def roundtrip : Bool := Id.run do
  let .ok (original, f) := box {} (.bytes sample) | return false
  let .ok (.ok (changed, g)) := call f original (words (.put 1 77)) | return false
  let .ok (.ok (part, h)) := call g changed (words (.slice 1 3)) | return false
  let .ok (.ok (size, k)) := call h part (words .len) | return false
  let .ok (.ok (byte, frame)) := call k original (words (.get 1)) | return false
  let .ok old := readBytes frame original | return false
  let .ok fresh := readBytes frame changed | return false
  let .ok sliced := readBytes frame part | return false
  return old == sample && fresh.data == #[32,77,255] && sliced.data == #[77,255]
    && size == fromU32 2 && byte == fromU32 0

def errors : Bool := Id.run do
  let .ok (w, f) := box {} (.bytes sample) | return false
  let .ok (.error .arithDomain) := call f w (words (.put 5 256)) | return false
  let .ok (.error .indexBounds) := call f w (words (.put 3 255)) | return false
  let .ok (.error .indexBounds) := call f w (words (.get 3)) | return false
  let .ok (.error .indexBounds) := call f w (words (.slice 4 2)) | return false
  let .ok (.error .invalidInput) := call f w (words (.slice 3 2)) | return false
  let .error .invalidValue := call f w (.get fromVoid) | return false
  let .error .invalidValue := call f (fromU32 7) .len | return false
  return true

#guard roundtrip
#guard errors

end RefinementTests
#assert_module_standard_axioms
