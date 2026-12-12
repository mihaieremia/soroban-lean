import SorobanLean.SDK.AddressBindings

/-! Protocol 30 decoded ledger imports. The input state must be the current,
    restored ledger with consistent contract data and executable references.
    These operations project successful effects, with enclosing frame rollback
    on error. Metering, object marshalling and diagnostics are external. -/

namespace SorobanLean.SDK.LedgerBindings
open SorobanLean.Host LedgerState

def hash32 (bytes : ByteArray) : Except HostError ContractTtl.Hash :=
  (Int256Codec.u256_val_from_be_bytes bytes).mapError fun _ => .hostError 4 9

def contractId : StrKey.Address → Except HostError Auth.ContractId
  | .contract id => .ok id
  | .account _ => .error (.hostError 4 2)

def getContractId (ctx : Context) (deployer : StrKey.Address) (salt : ByteArray) :
    Except HostError StrKey.Address := do
  let nonce ← hash32 salt
  return .contract (ContractId.derive (← ctx.networkId) (.fromAddress deployer nonce))

def getAssetContractId (ctx : Context) (asset : ByteArray) : Except HostError StrKey.Address := do
  let parsed ← (ContractId.decodeAsset asset).mapError HostError.ofXdrError
  return .contract (ContractId.derive (← ctx.networkId) (.fromAsset parsed))

def createExecutableTag (tag : ByteArray) : RuntimeVal := .executableTag tag

def extendCurrent (ctx : Context) (state : State) (threshold target : UInt32) :
    Except HostError State :=
  extendInstanceTtl ctx state ctx.contractId threshold target

def extendBoth (ctx : Context) (state : State) (who : StrKey.Address)
    (threshold target : UInt32) : Except HostError State := do
  extendInstanceTtl ctx state (← contractId who) threshold target

def extendV2 (ctx : Context) (state : State) (who : StrKey.Address)
    (scope : ContractTtl.Scope) (target minExtension maxExtension : UInt32) :
    Except HostError State := do
  extendInstanceTtlV2 ctx state (← contractId who) scope target minExtension maxExtension

private def extendPart (ctx : Context) (state : State) (who : StrKey.Address)
    (action : ContractTtl.Context → ContractTtl.State → Host.Storage.LedgerTime →
      Auth.ContractId → UInt32 → UInt32 → Except ContractTtl.Error ContractTtl.State)
    (threshold target : UInt32) : Except HostError State := do
  let id ← contractId who
  let refs := effectiveReferences state.store state.contractTtl
  let contractTtl ← (action ctx.ttlContext refs ctx.time id threshold target).mapError
    HostError.ofContractTtlError
  return {state with contractTtl, store := projectStorage contractTtl state.store}

def extendInstance (ctx : Context) (state : State) (who : StrKey.Address)
    (threshold target : UInt32) : Except HostError State :=
  extendPart ctx state who ContractTtl.extendInstance threshold target

def extendCode (ctx : Context) (state : State) (who : StrKey.Address)
    (threshold target : UInt32) : Except HostError State :=
  extendPart ctx state who ContractTtl.extendCode threshold target

theorem hash32_roundtrip (x : ContractTtl.Hash) :
    hash32 (Int256Codec.u256_val_to_be_bytes x) = .ok x := by
  simp [hash32, Int256Codec.u256_be_bytes_roundtrip, Except.mapError]

theorem derive_contract (ctx : Context) (deployer : StrKey.Address) (nonce : ContractTtl.Hash)
    (network : ContractId.NetworkId) (loaded : ctx.networkId = .ok network) :
    getContractId ctx deployer (Int256Codec.u256_val_to_be_bytes nonce) =
      .ok (.contract (ContractId.derive network (.fromAddress deployer nonce))) := by
  simp [getContractId, hash32_roundtrip, loaded, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem derive_asset (ctx : Context) (asset : ContractId.Asset) (network : ContractId.NetworkId)
    (loaded : ctx.networkId = .ok network) :
    getAssetContractId ctx (ContractId.encodeAsset asset) =
      .ok (.contract (ContractId.derive network (.fromAsset asset))) := by
  simp [getAssetContractId, loaded, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem current_is_both (ctx : Context) (state : State) (threshold target : UInt32) :
    extendCurrent ctx state threshold target =
      extendBoth ctx state (.contract ctx.contractId) threshold target := rfl

theorem account_not_instance (ctx : Context) (state : State) (id : Auth.ContractId)
    (threshold target : UInt32) :
    extendInstance ctx state (.account id) threshold target = .error (.hostError 4 2) := rfl

end SorobanLean.SDK.LedgerBindings
#assert_module_standard_axioms
