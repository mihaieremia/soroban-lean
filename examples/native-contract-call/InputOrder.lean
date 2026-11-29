import SorobanLean.Host.GuestCall
import SorobanLean.ProofAudit

namespace NativeContractCall.InputOrder

open SorobanLean.Host

/-- The three modes of the pinned native frame entry. -/
inductive ReentryMode where
  | prohibited
  | selfAllowed
  | allowed

structure CallParams where
  reentryMode : ReentryMode
  internalHostCall : Bool
  treatMissingFunctionAsNoop : Bool

structure Dispatch (Contract Symbol Val : Type) where
  contract : Contract
  function : Symbol
  args : List Val
  params : CallParams

inductive Step where
  | decodeVector
  | decodeAddress
  | callInternal

/-- The normal-return prefix of the reviewed LLBC. The typed arguments have
already crossed the native wrapper. The decoders account for their own host
effects. The dispatch case stops at entry to the child. Vec destruction,
unwinding, and wrapper admission are outside this projection. -/
def runPrefix
    (decodeVector : State → VectorObject → Except Error (List Val) × State)
    (decodeAddress : State → AddressObject → Except Error Contract × State)
    (state : State) (address : AddressObject) (symbol : Symbol) (args : VectorObject) :
    List Step × Except Error (Dispatch Contract Symbol Val) × State :=
  match decodeVector state args with
  | (.error error, next) => ([.decodeVector], .error error, next)
  | (.ok vector, next) =>
    match decodeAddress next address with
    | (.error error, last) => ([.decodeVector, .decodeAddress], .error error, last)
    | (.ok contract, last) =>
      ([.decodeVector, .decodeAddress, .callInternal],
        .ok ⟨contract, symbol, vector, ⟨.prohibited, false, false⟩⟩, last)

theorem call_and_try_call_exports (index : Nat) :
    GuestCall.operation ⟨"d", "_", index⟩ = some .call ∧
    GuestCall.operation ⟨"d", "0", index⟩ = some .tryCall :=
  ⟨rfl, rfl⟩

theorem vector_error_precedes_address
    (decodeVector : State → VectorObject → Except Error (List Val) × State)
    (decodeAddress : State → AddressObject → Except Error Contract × State)
    (state next : State) (address : AddressObject) (symbol : Symbol) (args : VectorObject)
    (error : Error) (decoded : decodeVector state args = (.error error, next)) :
    runPrefix decodeVector decodeAddress state address symbol args =
      ([.decodeVector], .error error, next) := by
  simp [runPrefix, decoded]

theorem address_error_precedes_child
    (decodeVector : State → VectorObject → Except Error (List Val) × State)
    (decodeAddress : State → AddressObject → Except Error Contract × State)
    (state next last : State) (address : AddressObject) (symbol : Symbol) (args : VectorObject)
    (vector : List Val) (error : Error)
    (decodedVector : decodeVector state args = (.ok vector, next))
    (decodedAddress : decodeAddress next address = (.error error, last)) :
    runPrefix decodeVector decodeAddress state address symbol args =
      ([.decodeVector, .decodeAddress], .error error, last) := by
  simp [runPrefix, decodedVector, decodedAddress]

theorem dispatch_uses_decoded_inputs_and_external_params
    (decodeVector : State → VectorObject → Except Error (List Val) × State)
    (decodeAddress : State → AddressObject → Except Error Contract × State)
    (state next last : State) (address : AddressObject) (symbol : Symbol) (args : VectorObject)
    (vector : List Val) (contract : Contract)
    (decodedVector : decodeVector state args = (.ok vector, next))
    (decodedAddress : decodeAddress next address = (.ok contract, last)) :
    runPrefix decodeVector decodeAddress state address symbol args =
      ([.decodeVector, .decodeAddress, .callInternal],
        .ok ⟨contract, symbol, vector, ⟨.prohibited, false, false⟩⟩, last) := by
  simp [runPrefix, decodedVector, decodedAddress]

end NativeContractCall.InputOrder

#audit_soroban_theorem NativeContractCall.InputOrder.call_and_try_call_exports
#audit_soroban_theorem NativeContractCall.InputOrder.vector_error_precedes_address
#audit_soroban_theorem NativeContractCall.InputOrder.address_error_precedes_child
#audit_soroban_theorem NativeContractCall.InputOrder.dispatch_uses_decoded_inputs_and_external_params
