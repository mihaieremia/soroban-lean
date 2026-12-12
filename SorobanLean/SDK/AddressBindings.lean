import SorobanLean.SDK.Address
import SorobanLean.Host.MuxedStrKey
import SorobanLean.ProofAudit

/-! Protocol 30 decoded address imports. Typed arguments have already
    passed object marshalling. Val arguments still require dynamic checks.
    The model uses canonical ASCII StrKeys, restored ledger entries and
    a coherent authorization frame stack. Allocation and metering are external. -/

namespace SorobanLean.SDK.AddressBindings
open SorobanLean.Host

def addressValue : StrKey.Address → RuntimeVal
  | .account key => .address key
  | .contract id => .contractAddress id

def muxedValue : MuxedStrKey.Address → RuntimeVal
  | .account key id => .muxedAccount key id
  | .contract hash id => .muxedContract hash id

private def input : RuntimeVal → Except HostError ByteArray
  | .bytes bytes | .string bytes => .ok bytes
  | _ => .error HostError.unexpectedType

def addressToStrkey (address : StrKey.Address) : RuntimeVal :=
  .string (StrKey.encode address)

def strkeyToAddress (key : RuntimeVal) : Except HostError StrKey.Address := do
  let some address := StrKey.decode (← input key) | throw HostError.invalidValue
  return address

def muxedAddressToStrkey : RuntimeVal → Except HostError RuntimeVal
  | .address key => .ok (addressToStrkey (.account key))
  | .contractAddress hash => .ok (addressToStrkey (.contract hash))
  | .muxedAccount key id => .ok (.string (MuxedStrKey.encode (.account key id)))
  | .muxedContract hash id => .ok (.string (MuxedStrKey.encode (.contract hash id)))
  | _ => .error HostError.unexpectedType

/-- This import also accepts regular account and contract addresses. -/
def strkeyToMuxedAddress (key : RuntimeVal) : Except HostError RuntimeVal := do
  let bytes ← input key
  if bytes.size = 56 then return addressValue (← strkeyToAddress key)
  let some address := MuxedStrKey.decode bytes | throw HostError.invalidValue
  return muxedValue address

private theorem regular_decode (a : StrKey.Address) (b : ByteArray)
    (len : b.size = 56) (decoded : StrKey.decode b = some a) :
    strkeyToAddress (.string b) = .ok a ∧
    strkeyToMuxedAddress (.bytes b) = .ok (addressValue a) := by
  simp only [strkeyToAddress, strkeyToMuxedAddress, input, Bind.bind, Except.bind,
    len, decoded, ↓reduceIte, Pure.pure, Except.pure]
  exact ⟨trivial, trivial⟩

theorem regular_roundtrip (a : StrKey.Address) :
    strkeyToAddress (addressToStrkey a) = .ok a ∧
    strkeyToMuxedAddress (.bytes (StrKey.encode a)) = .ok (addressValue a) :=
  regular_decode a _ (StrKey.encode_size a) (StrKey.decode_encode a)

private theorem muxed_decode (a : MuxedStrKey.Address) (b : ByteArray)
    (len : b.size = 69) (decoded : MuxedStrKey.decode b = some a) :
    strkeyToMuxedAddress (.string b) = .ok (muxedValue a) ∧
    strkeyToAddress (.bytes b) = .error HostError.invalidValue := by
  have wrong : StrKey.decode b = none := by simp [StrKey.decode, StrKey.decodeCanonical, len]
  simp [strkeyToMuxedAddress, strkeyToAddress, input, Bind.bind, Except.bind,
    len, decoded, wrong, Pure.pure, Except.pure]
  rfl

theorem muxed_roundtrip (a : MuxedStrKey.Address) :
    muxedAddressToStrkey (muxedValue a) = .ok (.string (MuxedStrKey.encode a)) ∧
    strkeyToMuxedAddress (.string (MuxedStrKey.encode a)) = .ok (muxedValue a) ∧
    strkeyToAddress (.bytes (MuxedStrKey.encode a)) = .error HostError.invalidValue :=
  ⟨by cases a <;> rfl, muxed_decode a _ (MuxedStrKey.encode_size a) (MuxedStrKey.decode_encode a)⟩

def getAddressExecutable (ctx : LedgerState.Context) (state : LedgerState.State)
    (address : StrKey.Address) : Except HostError RuntimeVal :=
  ((AddressExecutable.lookup ctx.executableAccounts ctx.ttlContext
    (LedgerState.effectiveReferences state.store state.contractTtl) address).mapError
    HostError.ofContractTtlError).map AddressExecutable.toVal

def requireAuthForArgs (ctx : LedgerState.Context) (state : LedgerState.State)
    (who : StrKey.Address) (args : List RuntimeVal) : Except HostError LedgerState.State :=
  Address.require_auth_address ctx state who (.explicit args)

/-- The decoded import spends the same projected source-account grant as the SDK. -/
theorem requireAuthForArgs_consumes {ctx : LedgerState.Context} {before after : LedgerState.State}
    {account : SourceAccountAuth.Account} {args : List RuntimeVal}
    (unsigned : before.signedAuthorization = none)
    (aligned : SourceAccountAuth.Aligned before.auth)
    (ok : requireAuthForArgs ctx before (.account account) args = .ok after) :
    Address.ConsumedFrame before after account (.explicit args) := by
  apply Address.require_auth_for_args_consumes_projected_frame
    (ctx := some ctx) (authFn := none) unsigned aligned
  simpa only [requireAuthForArgs, Address.require_auth_address, LedgerState.authorizeAddress,
    Address.require_auth_for_args, LedgerState.authorizeAddressOpt, unsigned] using ok

def authorizeAsCurrContract (state : LedgerState.State) (entries : List RuntimeVal) :
    Except HostError LedgerState.State := do
  let some frame := state.activeFrames.head? | throw (.hostError 2 7)
  let trees ← InvokerAuth.decodeWithInvoker frame.contract entries
  match state.signedAuthorization with
  | some sa => return {state with signedAuthorization := some (← sa.addInvokerGrants trees)}
  | none => return {state with auth := ← (state.auth.addInvokerGrants trees).mapError LedgerState.ofAuthError}

def getDelegatedSigners (frame : DelegatedAccountAuth.Context) (state : LedgerState.State) :
    Except HostError RuntimeVal :=
  ((DelegatedAccountAuth.getSigners frame state.delegatedAuth.head?).mapError
    DelegatedAccountAuth.Error.toHostError).map RuntimeVal.vector

end SorobanLean.SDK.AddressBindings
#assert_module_standard_axioms
