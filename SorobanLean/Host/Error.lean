import SorobanLean.Host.ContractTtl
import SorobanLean.Host.Ecdsa
import SorobanLean.Host.RuntimeVal
import SorobanLean.Host.Storage
import SorobanLean.Host.XdrReader

namespace SorobanLean.Host

/-- Wasm-free host execution error preserving Soroban ScError codes and contract errors. -/
inductive HostError where
  | hostError (kind code : UInt32)
  | contractError (code : UInt32)
  | unsupportedValue
  deriving DecidableEq, Repr

namespace HostError

def invalidValue : HostError := .hostError 8 2
def unexpectedType : HostError := .hostError 8 8
def invalidAction : HostError := .hostError 9 6
def internalError : HostError := .hostError 9 7

def ofStorageError : Storage.Error → HostError
  | .missingValue => .hostError 3 3
  | .exceededLimit => .hostError 3 5
  | .invalidAction => .hostError 3 6
  | .invalidInput => .hostError 3 2
  | .storageInternalError => .hostError 3 7
  | .contextInternalError => .hostError 2 7

def ofContractTtlError : ContractTtl.Error → HostError
  | .storage cause => ofStorageError cause
  | .unexpectedHashSize => .hostError 4 9

def ofEcdsaError : Ecdsa.Error → HostError
  | .invalidInput => .hostError 5 2
  | .unexpectedDigestSize => .hostError 4 9

def ofXdrError : XdrReader.Error → HostError
  | .invalidInput => .hostError 8 2
  | .exceededLimit => .hostError 2 5
  | .unexpectedType => .hostError 8 8
  | .unexpectedAddressType => .hostError 4 8
  | .unsupportedType => .unsupportedValue

/-- Recoverable cross-contract / auth failure codes, matching Soroban's `try_call` boundary.
Internal system errors (`code = 7`, or `code = 5` on storage/context) are non-recoverable. -/
def recoveryCode : HostError → Option ScError
  | .contractError code => some ⟨0, code⟩
  | .hostError kind code =>
    if kind = 0 then some ⟨0, code⟩
    else if code = 7 ∨ (code = 5 ∧ (kind = 3 ∨ kind = 7)) then none
    else some ⟨2, 6⟩
  | .unsupportedValue => none

theorem recoveryCode_contractError (code : UInt32) :
    recoveryCode (.contractError code) = some ⟨0, code⟩ := rfl

theorem recoveryCode_reentry_prohibited :
    recoveryCode (.hostError 2 6) = some ⟨2, 6⟩ := rfl

theorem recoveryCode_storage_exceededLimit :
    recoveryCode (.hostError 3 5) = none := rfl

theorem recoveryCode_budget_exceededLimit :
    recoveryCode (.hostError 7 5) = none := rfl

theorem recoveryCode_internalError {kind : UInt32} (nonContract : kind ≠ 0) :
    recoveryCode (.hostError kind 7) = none := by
  simp [recoveryCode, nonContract]

end HostError

end SorobanLean.Host
