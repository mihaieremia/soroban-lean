import Flow
import SorobanLean.ProofAudit

namespace CallerSelect

/-- Per-site observations of the callback dependencies, provided by the caller
of this control-flow model. The two tracing gates are separate observations. -/
inductive Test where
  | entryTracing | entryOk | refundOk | chargeOk | exitTracing | getterOk | exitOk
  | augmentedOk | checkOk | marshalOk | isI64 | lookupOk | refillOk

inductive Exit where
  | entryFailure | refundFailure | chargeFailure | exitFailure | checkFailure
  | marshalFailure | lookupFailure | refillFailure | success | badSignature | escalated
  deriving DecidableEq

inductive Code where
  | branch (test : Test) (yes no : Code)
  | step (event : CallerFlow.Step) (rest : Code)
  | stop (result : Exit)

abbrev Inputs := Test → Bool
abbrev Outcome := List CallerFlow.Step × Exit

def execute (t : Inputs) : Code → Outcome
  | .branch test yes no => if t test then execute t yes else execute t no
  | .step event rest =>
    let next := execute t rest
    (event :: next.1, next.2)
  | .stop result => ([], result)

def construct : List CallerFlow.Step :=
  [.moveCaller, .someCaller, .wrap, .borrow, .reborrow, .invokeGetter]

def access : List CallerFlow.Step := construct ++ [.borrowForLookup, .lookup]

def constructed (t : Inputs) : Bool :=
  (!t .entryTracing || t .entryOk) && t .refundOk && t .chargeOk

def reaches (t : Inputs) : Bool :=
  constructed t && (!t .exitTracing || t .exitOk) &&
    (!t .augmentedOk || (t .checkOk && t .marshalOk))

def finish (t : Inputs) (pending : Exit) : Outcome :=
  (access, if !t .lookupOk then .lookupFailure
           else if !t .refillOk then .refillFailure else pending)

def expected (t : Inputs) : Outcome :=
  if t .entryTracing && !t .entryOk then ([], .entryFailure)
  else if !t .refundOk then ([], .refundFailure)
  else if !t .chargeOk then ([], .chargeFailure)
  else if t .exitTracing && !t .exitOk then (construct, .exitFailure)
  else if !t .augmentedOk then finish t .escalated
  else if !t .checkOk then (construct, .checkFailure)
  else if !t .marshalOk then (construct, .marshalFailure)
  else finish t (if t .isI64 then .success else .badSignature)

end CallerSelect
#assert_module_standard_axioms
