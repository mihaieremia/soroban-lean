import SorobanLean.ProofAudit
import SorobanLean.Host.Events

namespace Failure.Journal

/-- Mutable iteration in order over a skipped suffix. True denotes success.
The payload can include diagnostic and ordinary events together. -/
def execute {α : Type} (flag : Bool) : Nat → List (α × Bool) → List (α × Bool)
  | _, [] => []
  | 0, (e, _) :: rest => (e, flag) :: execute flag 0 rest
  | n+1, e :: rest => e :: execute flag n rest

end Failure.Journal
#assert_module_standard_axioms
