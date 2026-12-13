import SorobanLean.Host.VecRefinement

namespace VecRefinementTests
open SorobanLean.Host GuestAbi Value VecRefinement

-- Use all fourteen guest imports, threading the same growing frame. The
-- original handles must retain their values even after additional exports.
def operations : Bool := Id.run do
  let .ok (.ok (empty, f)) := call {} .new | return false
  let .ok (.ok (a, f)) := call f (.pushFront empty (fromU32 10)) | return false
  let .ok (.ok (b, f)) := call f (.pushBack a (fromU32 20)) | return false
  let .ok (.ok (c, f)) := call f (.insert b (fromU32 1) (fromU32 15)) | return false
  let .ok (.ok (d, f)) := call f (.put c (fromU32 2) (fromU32 30)) | return false
  let .ok (.ok (e, f)) := call f (.append d b) | return false
  let .ok (.ok (s, f)) := call f (.slice e (fromU32 1) (fromU32 5)) | return false
  let .ok (.ok (t, f)) := call f (.del s (fromU32 2)) | return false
  let .ok (.ok (u, f)) := call f (.popBack t) | return false
  let .ok (.ok (v, f)) := call f (.popFront u) | return false
  let .ok (.ok (n, f)) := call f (.len t) | return false
  let .ok (.ok (x, f)) := call f (.get v (fromU32 0)) | return false
  let .ok (.ok (y, f)) := call f (.front t) | return false
  let .ok (.ok (z, f)) := call f (.back t) | return false
  let .ok old := readVec f b | return false
  return old == [.u32 10, .u32 20] && n == fromU32 3 && x == fromU32 30 &&
    y == fromU32 15 && z == fromU32 20

def hetero : Bool := Id.run do
  let .ok (b, f) := box {} (.bytes ⟨#[5,6]⟩) | return false
  let .ok (v, f) := box f (.vector [.bool true, .u32 3]) | return false
  let .ok (.ok (w, f)) := call f (.put v (fromU32 1) b) | return false
  let .ok (.ok (item, f)) := call f (.get w (fromU32 1)) | return false
  let .ok xs := readVec f w | return false
  let .ok bs := Refinement.readBytes f item | return false
  return xs == [.bool true, .bytes ⟨#[5,6]⟩] && bs.data == #[5,6]

def errors : Bool := Id.run do
  let .ok (.ok (a, f)) := call {} .new | return false
  let .ok (.error .indexBounds) := call f (.popFront a) | return false
  let .ok (.error .indexBounds) := call f (.get a (fromU32 0)) | return false
  let .ok (.ok (b, f)) := call f (.pushBack a fromVoid) | return false
  let .ok (.error .indexBounds) := call f (.slice b (fromU32 2) (fromU32 0)) | return false
  let .ok (.error .invalidInput) := call f (.slice b (fromU32 1) (fromU32 0)) | return false
  let .error .invalidValue := call f (.append a fromVoid) | return false
  let .error .invalidValue := call f (.get b a) | return false
  return true

#guard operations
#guard hetero
#guard errors

end VecRefinementTests
#assert_module_standard_axioms
