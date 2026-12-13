import SorobanLean.Host.Bytes
import SorobanLean.ProofAudit

namespace HostBytesReference
open SorobanLean.Host

inductive Observation where
  | scalar (value : Nat)
  | bytes (value : List UInt8)
  | objectIndexBounds
  | objectInvalidInput
  | valueArithDomain
  deriving DecidableEq

def observe {α : Type} (success : α → Observation) (result : Except Bytes.Error α) : Observation :=
  match result with
  | .ok value => success value
  | .error .indexBounds => .objectIndexBounds
  | .error .invalidInput => .objectInvalidInput
  | .error .arithDomain => .valueArithDomain

def array (result : Except Bytes.Error ByteArray) : Observation :=
  observe (fun b => .bytes b.data.toList) result

def scalar (result : Except Bytes.Error Nat) : Observation :=
  observe .scalar result

end HostBytesReference
