import SorobanLean.ProofAudit

namespace TraceFlow

/-- Each observation includes failure to acquire the corresponding shared borrow.
    On a successful hook borrow the bit records presence, not the hook's outcome. -/
inductive Read where
  | busy | no | yes
deriving DecidableEq, Repr

inductive Event where
  | readDisable | releaseDisable | readHook | releaseHook | dropHookError
deriving DecidableEq, Repr

inductive Test where
  | disableOk | disabled | hookOk
deriving Repr

inductive Code where
  | emit (e : Event) (next : Code)
  | branch (t : Test) (yes no : Code)
  | reject
  | present
  | invalid

def run (d h : Read) : Code → Option (Bool × List Event)
  | .invalid => none
  | .reject => some (false, [])
  | .present => some (decide (h = .yes), [])
  | .emit e next => (run d h next).map fun (v, es) => (v, e :: es)
  | .branch t yes no =>
    let cond : Bool := match t with
      | .disableOk => decide (d ≠ .busy)
      | .disabled => decide (d = .yes)
      | .hookOk => decide (h ≠ .busy)
    if cond then run d h yes else run d h no

def events (d h : Read) : List Event :=
  let first := if d = .busy then [Event.readDisable] else [.readDisable, .releaseDisable]
  if d = .yes then first else
    first ++ [.readHook, if h = .busy then .dropHookError else .releaseHook]

/-- External hooks can change state or return an error. Re-run the gate at
    each site. A decision at entry gives no assumption about the return site. -/
def invoke {S E : Type} (code : Code) (d h : Read) (applyEvent : S → Event → S)
    (callback : S → S × Except E Unit) (s : S) : Option (S × Except E Unit) := do
  let (enabled, es) ← run d h code
  let t := es.foldl applyEvent s
  return if enabled then callback t else (t, .ok ())

end TraceFlow
#assert_module_standard_axioms
