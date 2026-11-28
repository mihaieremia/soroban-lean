import SorobanLean.Host.ContractCreation
import SorobanLean.Host.GuestAuth

namespace SorobanLean.Host.CreationAuth

open SorobanLean.Wasm (Trap)

def frame (request : ContractCreation.Request) (deployer : StrKey.Address) :
    Auth.Invocation RuntimeVal :=
  let (who, address) := match deployer with
    | .account who => (who, RuntimeVal.address who)
    | .contract who => (who, RuntimeVal.contractAddress who)
  let salt := match request.preimage with
    | .fromAddress _ salt => Int256Codec.u256_val_to_be_bytes salt
    | .fromAsset _ => ByteArray.empty
  ⟨who, Auth.creationFrameMarker,
    [address, .bytes salt, GuestExecutableUpdate.executableValue request.executable,
      .vector request.constructorArgs]⟩

def authorize (state : SourceAccountAuth.State) (request : ContractCreation.Request) :
    Except Trap SourceAccountAuth.State :=
  match request.deployer with
  | none => .ok state
  | some deployer =>
    let pushed := state.pushFrame (frame request deployer)
    match deployer with
    | .account who => (SourceAccountAuth.authorize pushed who .current).mapError GuestAuth.authTrap
    | .contract who =>
      (SourceAccountAuth.authorizeContract pushed who .current).mapError GuestAuth.authTrap

def finish (state : SourceAccountAuth.State) (request : ContractCreation.Request) :
    SourceAccountAuth.State :=
  if request.deployer.isSome then state.popFrame else state

theorem frame_is_not_contract (request : ContractCreation.Request) (deployer : StrKey.Address) :
    (frame request deployer).isContractCall = false := by
  cases deployer <;> simp [frame, Auth.Invocation.isContractCall]

theorem asset_requires_no_deployer (state : SourceAccountAuth.State) (asset : ContractId.Asset)
    (args : List RuntimeVal) :
    authorize state ⟨.fromAsset asset, .stellarAsset, args⟩ = .ok state := rfl

theorem direct_deployer_authorized (state : SourceAccountAuth.State) (request : ContractCreation.Request)
    (who : Auth.ContractId) (caller : Auth.Invocation RuntimeVal) (ancestors : List (Auth.Invocation RuntimeVal))
    (deployer : request.deployer = some (.contract who))
    (active : state.frames = caller :: ancestors) (direct : caller.contract = who)
    (contractCall : caller.isContractCall = true) :
    authorize state request = .ok (state.pushFrame (frame request (.contract who))) := by
  simp [authorize, deployer, SourceAccountAuth.authorizeContract, SourceAccountAuth.State.pushFrame,
    active, direct, contractCall, Except.mapError]

end SorobanLean.Host.CreationAuth
