import LedgerBorrow

namespace Lifecycle

/-- D represents the value behind a dyn Debug reference. -/
inductive Event (D E : Type) where
  | envCall (name : String) (args : List D)
  | envRet (name : String) (result : Except E D)

/-- The host still holds its own shared guard on normal callback return.
    Nested reads may have changed the count, so its value is not fixed. -/
structure Reply (E S : Type) where
  result : Except E Unit
  flag : BitVec 64
  rest : S
  positive : 0 < flag.toInt

structure Hooks (H D E S : Type) where
  invoke : H → Event D E → BitVec 64 → S → Reply E S
  report : String → String → String → BitVec 64 → S → E × BitVec 64 × S

abbrev Outcome (E S : Type) := Except E Unit × BitVec 64 × S

variable {H D E S : Type}

def release (r : Reply E S) : Outcome E S :=
  (r.result, r.flag - 1, r.rest)

def run (ops : Hooks H D E S) (ev : Event D E) (flag : BitVec 64)
    (hook : Option H) (s : S) : Outcome E S :=
  if LedgerBorrow.available flag then
    match hook with
    | none => (.ok (), flag, s)
    | some h => release (ops.invoke h ev (flag + 1) s)
  else
    let r := ops.report "Context" "InternalError" "host.0.trace_hook.try_borrow failed" flag s
    (.error r.1, r.2)

end Lifecycle
#assert_module_standard_axioms
