import Aligned

namespace srbl_host30
open Aeneas Aeneas.Std

/-- Arbitrary immutable representation of fields never inspected by the fuel path. -/
def StorePayload := Nat → BitVec 8

/-- This path only reads through the engine Arc. Its identity and all metadata
are carried along as an uninterpreted frame. -/
structure alloc.sync.Arc (T : Type) where
  metadata : StorePayload
  value : T

def alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref
    {T : Type} (_ : Type) (a : alloc.sync.Arc T) : Result T := .ok a.value

def core.result.Result.ok {T E : Type} (r : core.result.Result T E) : Result (Option T) :=
  .ok (match r with | .Ok v => some v | .Err _ => none)

end srbl_host30
#assert_module_standard_axioms
