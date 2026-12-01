import SorobanLean.Host.InvokeContractXdr
import SorobanLean.Host.SignedAuthorization

namespace SorobanLean.Host.AuthorizationXdr

open ScValDecode (Error Parsed Reader readU32 readBE readAddress readValue readToEnd
  requireDepth xdrDepthLimit)
open SignedAuthorization (Grant PayloadVersion Credential)

/-- Source-account, Address, and AddressV2 credentials share the native
root invocation layout. Guest value conversion is deferred until the
authorization manager is installed, after all outer XDR has been read. -/
private def readAddressCredential (version : PayloadVersion) : Reader (Parsed Credential) := do
  let address ← readAddress (xdrDepthLimit - 3)
  let nonce := BitVec.ofNat 64 (← readBE 8)
  let expiration := UInt32.ofNat (← readU32)
  let signature ← readValue (xdrDepthLimit - 3)
  return do
    let address ← address
    let address ← match address with
      | .address id => pure (StrKey.Address.account id)
      | .contractAddress id => pure (StrKey.Address.contract id)
      | _ => throw .unexpectedAddressType
    return .address ⟨address, version, nonce, expiration, ← signature, none⟩

private def readCredential : Reader (Parsed Credential) := do
  match ← readU32 with
  | 0 => return .ok .source
  | 1 => readAddressCredential .legacy
  | 2 => readAddressCredential .withAddress
  | 3 => throw .unsupportedType
  | _ => throw .invalidInput

private def readFunction (depth : Nat) : Reader (Parsed AuthPayload.Function) := do
  requireDepth depth 3
  match ← readU32 with
  | 0 =>
    let address ← readAddress (depth - 2)
    -- Account-address invocation targets are outside this contract-call reader.
    let .ok (.contractAddress contract) := address | throw .unsupportedType
    let call ← InvokeContractXdr.readCall contract (depth - 2)
    return call.arguments.map (.contract (.contract contract) call.functionName)
  | 1 | 2 => throw .unsupportedType
  | _ => throw .invalidInput

mutual
  private def readInvocation : Nat → Reader (Parsed AuthPayload.Invocation)
    | 0 | 1 => throw .exceededLimit
    | depth + 2 => do
      let function ← readFunction (depth + 1)
      requireDepth (depth + 2) 3
      let count ← readU32
      let children ← readChildren depth count []
      return do
        return .node (← function) (← children.mapM id)
  termination_by depth => (depth, 0)
  decreasing_by apply Prod.Lex.left; omega

  private def readChildren (depth : Nat) : Nat → List (Parsed AuthPayload.Invocation) →
      Reader (List (Parsed AuthPayload.Invocation))
    | 0, acc => pure acc.reverse
    | count + 1, acc => do
      let child ← readInvocation depth
      readChildren depth count (child :: acc)
  termination_by count _ => (depth, count + 1)
  decreasing_by all_goals (apply Prod.Lex.right; omega)
end

def read : Reader (Parsed Grant) := do
  let credential ← readCredential
  let root ← readInvocation (xdrDepthLimit - 1)
  return do
    return ⟨← credential, ← root⟩

def decode (bytes : ByteArray) : Except Error (Parsed Grant) :=
  readToEnd read bytes

end SorobanLean.Host.AuthorizationXdr
