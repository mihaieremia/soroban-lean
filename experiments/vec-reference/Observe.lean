import SorobanLean.Host.CollectionAbi
import SorobanLean.ProofAudit

namespace HostVecReference
open SorobanLean.Host

inductive Observation where
  | scalar (value : Nat)
  | vector (value : List Nat)
  | void
  | objectIndexBounds
  | objectInvalidInput
  | unexpected
  deriving DecidableEq

def observe {α : Type} (success : α → Observation) (result : Except VectorModel.Error α) : Observation :=
  match result with
  | .ok value => success value
  | .error .indexBounds => .objectIndexBounds
  | .error .invalidInput => .objectInvalidInput
  | .error .arithDomain => .unexpected

def vector := observe Observation.vector
def scalar := observe Observation.scalar

def word (x : Nat) : RuntimeVal := .u32 (BitVec.ofNat 32 x)

def index (result : Except VectorModel.Error RuntimeVal) : Observation :=
  observe (fun v => match v with
    | .void => .void
    | .u32 x => .scalar x.toNat
    | _ => .unexpected) result

def packed (result : Except VectorModel.Error (BitVec 64)) : Observation :=
  observe (fun v => .scalar v.toNat) result

end HostVecReference
