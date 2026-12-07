import SorobanLean.Host.ContractCreation
import SorobanLean.Host.SourceAccountAuth

namespace SorobanLean.Host.CreationAuth

def frame (request : ContractCreation.Request) (deployer : StrKey.Address) :
    Auth.Invocation RuntimeVal :=
  let (who, address) := match deployer with
    | .account who => (who, RuntimeVal.address who)
    | .contract who => (who, RuntimeVal.contractAddress who)
  let salt := match request.preimage with
    | .fromAddress _ salt => Int256Codec.u256_val_to_be_bytes salt
    | .fromAsset _ => ByteArray.empty
  ⟨who, Auth.creationFrameMarker,
    [address, .bytes salt, ContractCreation.executableValue request.executable,
      .vector request.constructorArgs]⟩

def authorizeWith (push : Auth.Invocation RuntimeVal → σ → σ)
    (authAccount : σ → Auth.ContractId → Except HostError σ)
    (authContract : σ → Auth.ContractId → Except HostError σ)
    (state : σ) (request : ContractCreation.Request) : Except HostError σ :=
  match request.deployer with
  | none => .ok state
  | some deployer =>
    let pushed := push (frame request deployer) state
    match deployer with
    | .account who => authAccount pushed who
    | .contract who => authContract pushed who

def authorize (state : SourceAccountAuth.State) (request : ContractCreation.Request) :
    Except HostError SourceAccountAuth.State :=
  authorizeWith (fun f s => s.pushFrame f)
    (fun s who => (SourceAccountAuth.authorize s who .current).mapError SourceAccountAuth.Error.toHostError)
    (fun s who => (SourceAccountAuth.authorizeContract s who .current).mapError SourceAccountAuth.Error.toHostError)
    state request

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
  simp [authorize, authorizeWith, deployer, SourceAccountAuth.authorizeContract, InvokerAuth.tryAuthorize,
    SourceAccountAuth.State.pushFrame, active, direct, contractCall, Except.mapError]

/-- Indirect self-authorization through `A -> B -> CreateContract(deployer = A)`:
    the `CreateContractHostFn` frame (`isContractCall = false`) does not skip `A`'s invoker grant. -/
theorem indirect_deployer_authorized (state : SourceAccountAuth.State) (request : ContractCreation.Request)
    (deployerContract : Auth.ContractId)
    (callerFrame : Auth.Invocation RuntimeVal) (ancestors : List (Auth.Invocation RuntimeVal))
    (grant : InvokerAuth.Tracker)
    (deployer : request.deployer = some (.contract deployerContract))
    (active : state.frames = callerFrame :: ancestors)
    (indirect : callerFrame.contract ≠ deployerContract)
    (grantorEq : grant.grantor = deployerContract)
    (singleTracker : state.invokerTrackers = [grant])
    (grantFrames : grant.invocation.frames = [⟨callerFrame, none⟩])
    (grantTree : grant.invocation.root = .node (frame request (.contract deployerContract)) [])
    (fresh : [] ∉ grant.invocation.consumed) :
    let pushed := state.pushFrame (frame request (.contract deployerContract))
    authorize state request = .ok { pushed with invokerTrackers :=
      [{ grant with invocation := {
          root := grant.invocation.root
          consumed := [] :: grant.invocation.consumed
          frames := [⟨frame request (.contract deployerContract), some []⟩, ⟨callerFrame, none⟩] } }] } := by
  have hExtend : (grant.push (frame request (.contract deployerContract))).invocation.extendMatch true .current =
      some ([], ⟨grant.invocation.root, [] :: grant.invocation.consumed,
        [⟨frame request (.contract deployerContract), some []⟩, ⟨callerFrame, none⟩]⟩) := by
    simp [InvokerAuth.Tracker.push, Auth.Tracker.push, Auth.Tracker.extendMatch, Auth.nearestMatched,
      Auth.select, Auth.Invocation.withArgs, grantFrames, grantTree, Auth.Tree.invocation, fresh]
  have hAuth := SourceAccountAuth.authorizeContract_indirect_create_self_auth
    (state.pushFrame (frame request (.contract deployerContract))) deployerContract
    (frame request (.contract deployerContract)) callerFrame ancestors
    (grant.push (frame request (.contract deployerContract))) .current [] _
    (by simp [SourceAccountAuth.State.pushFrame, active])
    (frame_is_not_contract request (.contract deployerContract)) indirect grantorEq
    (by simp [SourceAccountAuth.State.pushFrame, InvokerAuth.pushTrackers, singleTracker]) hExtend
  simp [authorize, authorizeWith, deployer, hAuth, Except.mapError]; rfl

end SorobanLean.Host.CreationAuth
