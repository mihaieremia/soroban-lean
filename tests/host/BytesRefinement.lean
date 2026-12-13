import SorobanLean.Host.BytesRefinement
open SorobanLean.Host GuestAbi Value BytesRefinement

namespace ByteOperationTests

def b : ByteArray := ⟨#[11, 12, 13]⟩
def frame : Frame := ⟨[.bytes b], [packFields 1 0 72]⟩
def arg : Arg frame := ⟨(72, b), rfl⟩

example : call frame (.get 72 (fromU32 2)) = .ok (fromU32 13, frame) := by rfl
example : call frame (.len 72) = .ok (fromU32 3, frame) := by rfl
example : call frame (.front 72) = .ok (fromU32 11, frame) := by rfl
example : call frame (.back 72) = .ok (fromU32 13, frame) := by rfl
example : call frame (.get 72 (fromU32 3)) = .error (.hostError 4 1) := by rfl
example : call frame (.get 72 72) = .error .invalidValue := by rfl
example : call frame (.append 72 73) = .error .invalidValue := by rfl
example : call frame (.slice 72 (fromU32 3) (fromU32 1)) = .error (.hostError 4 2) := by rfl
example : call frame (.slice 72 (fromU32 4) (fromU32 1)) = .error (.hostError 4 1) := by rfl
example : call frame (.insert 72 (fromU32 9) (fromU32 256)) = .error (.hostError 8 0) := by rfl
example : call frame (.put 72 (fromU32 9) (fromU32 256)) = .error (.hostError 8 0) := by rfl

def checkResult (op : Op (Arg frame) U) (xs : List UInt8) : Prop :=
  call frame (BytesRefinement.pack op) =
    .ok (packFields 2 0 72, ⟨[.bytes b, Refinement.asBytes xs], [packFields 1 0 72, packFields 3 0 72]⟩)

example : checkResult .new [] := by rfl
example : checkResult (.append arg arg) [11,12,13,11,12,13] := by rfl
example : checkResult (.del arg 1) [11,13] := by unfold checkResult; rw [call_refines]; rfl
example : checkResult (.put arg 1 9) [11,9,13] := by rfl
example : checkResult (.pop arg) [11,12] := by rfl
example : checkResult (.insert arg 3 255) [11,12,13,255] := by unfold checkResult; rw [call_refines]; rfl
example : checkResult (.push arg 0) [11,12,13,0] := by rfl
example : checkResult (.slice arg 1 3) [12,13] := by rfl

open Meter
example (r : Schedule) (i : U) : charges r (.get b i) = (bytesGet b (UInt32.ofBitVec i)).charges r := rfl
example (r : Schedule) : charges r (.put b 3 256) = [request r .VisitObject] := rfl
example (r : Schedule) : charges r (.put b 3 255) =
    [request r .VisitObject, request r .VisitObject, request r .MemCpy (some 24),
     request r .MemAlloc (some 3), request r .MemCpy (some 3)] := rfl
example (r : Schedule) : charges r (.del b 3) = [request r .VisitObject, request r .VisitObject] := rfl
example (r : Schedule) (fuel : UInt64) (s : Budget.State) :
    ((metered (.put arg 3 256)).invoke r fuel s).1 = .ok (.error (.hostError 8 0)) ↔
      Fits s ((metered (.put arg 3 256)).trace r fuel) :=
  invoke_domain_error (.put arg 3 256) _ _ _ rfl

end ByteOperationTests
#assert_module_standard_axioms
