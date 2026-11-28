import SorobanLean.Host.AuthPayload
import SorobanLean.Host.AuthNonce
import SorobanLean.Host.ClassicAccountAuth
import SorobanLean.Host.GuestDelegatedAccountAuth
import SorobanLean.Host.GuestCall
import SorobanLean.Host.CreationAuth

namespace SorobanLean.Host.SignedAuthorization

open SorobanLean.Wasm (Trap)

abbrev Value := RuntimeVal
abbrev Invocation := Auth.Invocation Value

inductive PayloadVersion where
  | legacy
  | withAddress

structure AddressCredential where
  address : StrKey.Address
  version : PayloadVersion
  nonce : BitVec 64
  expiration : UInt32
  signature : Value
  signers : Option (List DelegatedAccountAuth.Signer) := none

inductive Credential where
  | source
  | address (credential : AddressCredential)

structure Grant where
  credential : Credential
  root : AuthPayload.Invocation

structure Tracker where
  grant : Grant
  matching : Auth.Tracker Value
  verified : Bool := false
  borrowed : Bool := false

structure Context where
  network : ContractId.NetworkId
  time : Storage.LedgerTime
  nonceContext : AuthNonce.Context

/-- Effects are the caller's ledger and runtime state. A savepoint captures them
    together with nonce writes, verification and invocation consumption. -/
structure State (Effects : Type u) where
  source : SourceAccountAuth.Account
  frames : List Invocation
  trackers : List Tracker
  nonces : AuthNonce.State
  effects : Effects
  invokerTrackers : List InvokerAuth.Tracker := []

def State.withEffects (state : State Before) (effects : After) : State After :=
  ⟨state.source, state.frames, state.trackers, state.nonces, effects, state.invokerTrackers⟩

def invalidAction : Trap := .hostError 9 6
def internalError : Trap := .hostError 9 7

private def inertInvocation : Invocation :=
  ⟨0, Auth.creationFrameMarker ++ Auth.creationFrameMarker, []⟩

private def matchingInvocation : AuthPayload.Function → Except Trap Invocation
  | .contract (.contract id) name arguments => do
    let _ ← SymbolCodec.validateObject name
    let some symbol := String.fromUTF8? name | throw AuthNonce.invalidExpiration
    return ⟨id, symbol, arguments⟩
  | .contract (.account _) _ _ => .ok inertInvocation
  | .create request => .ok (request.deployer.elim inertInvocation (CreationAuth.frame request ·))

mutual
  private def matchingTree : AuthPayload.Invocation → Except Trap (Auth.Tree Value)
    | .node function children => do
      return .node (← matchingInvocation function) (← matchingChildren children)
  termination_by invocation => sizeOf invocation
  decreasing_by all_goals (simp_wf <;> omega)

  private def matchingChildren : List AuthPayload.Invocation → Except Trap (List (Auth.Tree Value))
    | [] => .ok []
    | child :: rest => do
      return (← matchingTree child) :: (← matchingChildren rest)
  termination_by children => sizeOf children
  decreasing_by all_goals (simp_wf <;> omega)
end

def State.ofGrants (source : SourceAccountAuth.Account) (grants : List Grant)
    (nonces : AuthNonce.State) (effects : Effects) : Except Trap (State Effects) := do
  let trackers ← grants.mapM fun grant => do
    if let .address credential := grant.credential then
      if let some signers := credential.signers then
        let .withAddress := credential.version | throw AuthNonce.invalidExpiration
        let _ ← (DelegatedAccountAuth.Tracker.ofSigners signers).mapError GuestDelegatedAccountAuth.errorTrap
    let root ← matchingTree grant.root
    return { grant, matching := { root } : Tracker }
  return { source, frames := [], trackers, nonces, effects }

def State.pushFrame (state : State Effects) (invocation : Invocation) : State Effects :=
  { state with frames := invocation :: state.frames
               trackers := state.trackers.map fun tracker =>
                 if tracker.borrowed then tracker
                 else { tracker with matching := tracker.matching.push invocation }
               invokerTrackers := state.invokerTrackers.map (·.push invocation) }

def State.popFrame (state : State Effects) : State Effects :=
  { state with frames := state.frames.drop 1
               trackers := state.trackers.map fun tracker =>
                 if tracker.borrowed then tracker else { tracker with matching := tracker.matching.pop }
               invokerTrackers := InvokerAuth.expire
                 (state.invokerTrackers.map InvokerAuth.Tracker.pop) }

def State.start (source : SourceAccountAuth.Account) (grants : List Grant)
    (nonces : AuthNonce.State) (effects : Effects) (invocation : Invocation) :
    Except Trap (State Effects) :=
  (State.ofGrants source grants nonces effects).map (·.pushFrame invocation)

/-- Restore the pre-child savepoint and expire invoker grants scoped to that child. -/
def State.afterFailedChild (savepoint : State Effects) : State Effects :=
  { savepoint with invokerTrackers := InvokerAuth.expire savepoint.invokerTrackers }

def State.addInvokerGrants (state : State Effects) (trees : List (Auth.Tree Value)) :
    Except Trap (State Effects) :=
  match state.frames with
  | [] => .error internalError
  | current :: _ => .ok { state with
      invokerTrackers := state.invokerTrackers ++ trees.map (InvokerAuth.Tracker.start current.contract) }

structure Check where
  address : StrKey.Address
  payload : ByteArray
  signature : Value
  contexts : List Value
  signers : Option (List DelegatedAccountAuth.Signer)

/-- An authentication effect can use other trackers during reentrant calls. Its
    invocation frames must be balanced when it returns. -/
abbrev Authenticate (Effects : Type u) := State Effects → Check → Except Trap (State Effects)

private def addressValue : StrKey.Address → Value
  | .account key => .address key
  | .contract hash => .contractAddress hash

private def symbol (name : String) : Value := .symbol name.toUTF8

private def encodeContext : AuthPayload.Function → Except Trap Value
  | .contract address name arguments =>
    .ok (.vector [symbol "Contract", .map [
      (symbol "args", .vector arguments), (symbol "contract", addressValue address),
      (symbol "fn_name", .symbol name)]])
  | .create request => do
    if request.executable = .stellarAsset then throw AuthNonce.invalidExpiration
    let .fromAddress _ salt := request.preimage | throw AuthNonce.invalidExpiration
    let executable := GuestExecutableUpdate.executableValue request.executable
    let fields := [(symbol "executable", executable),
      (symbol "salt", .bytes (Int256Codec.u256_val_to_be_bytes salt))]
    if request.constructorArgs.isEmpty then
      return .vector [symbol "CreateContractHostFn", .map fields]
    else
      return .vector [symbol "CreateContractWithCtorHostFn",
        .map ((symbol "constructor_args", .vector request.constructorArgs) :: fields)]

mutual
  private def contexts : AuthPayload.Invocation → Except Trap (List Value)
    | .node function children => do
      return (← encodeContext function) :: (← childContexts children)
  termination_by invocation => sizeOf invocation
  decreasing_by all_goals (simp_wf <;> omega)

  private def childContexts : List AuthPayload.Invocation → Except Trap (List Value)
    | [] => .ok []
    | child :: rest => do
      return (← contexts child) ++ (← childContexts rest)
  termination_by children => sizeOf children
  decreasing_by all_goals (simp_wf <;> omega)
end

private def authenticationTrap (trap : Trap) : Trap :=
  if (GuestCall.recoveryCode trap).isSome then invalidAction else trap

private def check (ctx : Context) (credential : AddressCredential)
    (root : AuthPayload.Invocation) : Except Trap Check := do
  let domain := match credential.version with
    | .legacy => AuthPayload.Domain.legacy
    | .withAddress => .withAddress credential.address
  let payload ← AuthPayload.digest ctx.network domain credential.nonce credential.expiration root
  return ⟨credential.address, payload, credential.signature, ← contexts root, credential.signers⟩

private def Tracker.matches (tracker : Tracker) (source : SourceAccountAuth.Account)
    (address : StrKey.Address) : Bool :=
  !tracker.borrowed && match tracker.grant.credential with
    | .source => address == .account source
    | .address credential => address == credential.address

private def select (source : SourceAccountAuth.Account) (address : StrKey.Address)
    (allowRoot : Bool) (args : Auth.Args Value) :
    List (Tracker × Nat) → Option (Nat × Tracker)
  | [] => none
  | (tracker, index) :: remaining =>
    if tracker.matches source address then
      match tracker.matching.extendMatch allowRoot args with
      | some (_, matching) => some (index, { tracker with matching })
      | none => select source address allowRoot args remaining
    else select source address allowRoot args remaining

private def tryInvoker (state : State Effects) (address : StrKey.Address)
    (args : Auth.Args Value) : Option (State Effects) := do
  let .contract who := address | none
  let current :: invoker :: _ := state.frames | none
  if invoker.isContractCall && invoker.contract == who then some state
  else
    let invokerTrackers ← InvokerAuth.consumeFirst current.contract who args state.invokerTrackers
    some { state with invokerTrackers }

/-- The first matching entry is decisive. Authentication runs before expiration
    and nonce checks. The caller uses the returned state only on success. -/
def authorize (ctx : Context) (authenticate : Authenticate Effects) (state : State Effects)
    (address : StrKey.Address) (args : Auth.Args Value) : Except Trap (State Effects) := do
  if state.frames.isEmpty then throw internalError
  if let some next := tryInvoker state address args then return next
  let allowRoot := !(state.trackers.any fun tracker =>
    tracker.matches state.source address && SourceAccountAuth.blocksNewRoot tracker.matching)
  let some (index, tracker) := select state.source address allowRoot args state.trackers.zipIdx
    | throw invalidAction
  let matched := { state with trackers := state.trackers.set index tracker }
  if tracker.verified then return matched
  match tracker.grant.credential with
  | .source =>
    return { matched with trackers := matched.trackers.set index { tracker with verified := true } }
  | .address credential =>
    let borrowed := { matched with trackers := matched.trackers.set index { tracker with borrowed := true } }
    let request ← (check ctx credential tracker.grant.root).mapError authenticationTrap
    let authenticated ← (authenticate borrowed request).mapError authenticationTrap
    let key : AuthNonce.Key := ⟨credential.address, credential.nonce⟩
    let nonces ← AuthNonce.consume ctx.nonceContext ctx.time authenticated.nonces key credential.expiration
    return { authenticated with
      nonces
      trackers := authenticated.trackers.set index { tracker with verified := true } }

end SorobanLean.Host.SignedAuthorization
