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

def authenticationTrap (trap : Trap) : Trap :=
  if (GuestCall.recoveryCode trap).isSome then invalidAction else trap

def AddressCredential.domain (credential : AddressCredential) : AuthPayload.Domain :=
  match credential.version with
  | .legacy => .legacy
  | .withAddress => .withAddress credential.address

private def check (ctx : Context) (credential : AddressCredential)
    (root : AuthPayload.Invocation) : Except Trap Check := do
  let payload ← AuthPayload.digest ctx.network credential.domain credential.nonce credential.expiration root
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

/-- The nonce is requested only after the selected address credential
authenticates successfully. Its tracker is marked verified on commit. -/
inductive Decision (Effects : Type u) where
  | ready (state : State Effects)
  | consume (state : State Effects) (index : Nat) (tracker : Tracker)
      (key : AuthNonce.Key) (expiration : UInt32)

def Decision.finish (ctx : Context) : Decision Effects → Except Trap (State Effects)
  | .ready state => .ok state
  | .consume state index tracker key expiration => do
    let nonces ← AuthNonce.consume ctx.nonceContext ctx.time state.nonces key expiration
    return { state with
      nonces
      trackers := state.trackers.set index { tracker with verified := true } }

/-- The first matching entry is decisive. Authentication runs before
expiration and nonce checks. -/
def authorizeBeforeNonceWith {m : Type → Type v} [Monad m] [MonadExceptOf Trap m]
    (ctx : Context) (prepare : AddressCredential → AuthPayload.Invocation → Except Trap Check →
      (Check → m (Decision Effects)) → m (Decision Effects))
    (authenticate : State Effects → Check → m (State Effects)) (state : State Effects)
    (address : StrKey.Address) (args : Auth.Args Value) : m (Decision Effects) := do
  if state.frames.isEmpty then throw internalError
  if let some next := tryInvoker state address args then return .ready next
  let allowRoot := !(state.trackers.any fun tracker =>
    tracker.matches state.source address && SourceAccountAuth.blocksNewRoot tracker.matching)
  let some (index, tracker) := select state.source address allowRoot args state.trackers.zipIdx
    | throw invalidAction
  let matched := { state with trackers := state.trackers.set index tracker }
  if tracker.verified then return .ready matched
  match tracker.grant.credential with
  | .source =>
    return .ready { matched with trackers := matched.trackers.set index { tracker with verified := true } }
  | .address credential =>
    let borrowed := { matched with trackers := matched.trackers.set index { tracker with borrowed := true } }
    prepare credential tracker.grant.root (check ctx credential tracker.grant.root) fun request => do
      let authenticated ← authenticate borrowed request
      return .consume authenticated index tracker ⟨credential.address, credential.nonce⟩ credential.expiration

def authorizeBeforeNonce (ctx : Context) (authenticate : Authenticate Effects) (state : State Effects)
    (address : StrKey.Address) (args : Auth.Args Value) : Except Trap (Decision Effects) :=
  authorizeBeforeNonceWith ctx (fun _ _ result next => result.mapError authenticationTrap >>= next)
    (fun pending request => (authenticate pending request).mapError authenticationTrap)
    state address args

def authorize (ctx : Context) (authenticate : Authenticate Effects) (state : State Effects)
    (address : StrKey.Address) (args : Auth.Args Value) : Except Trap (State Effects) :=
  authorizeBeforeNonce ctx authenticate state address args >>= Decision.finish ctx

private theorem tryInvoker_preserves_effects {before after : State Effects} {address args}
    (ran : tryInvoker before address args = some after) : after.effects = before.effects := by
  simp only [tryInvoker, Bind.bind, Option.bind] at ran
  repeat' first | contradiction | split at ran
  all_goals
    simp only [Option.some.injEq] at ran
    subst after
    rfl

def Decision.reached : Decision Effects → State Effects
  | .ready state | .consume state _ _ _ _ => state

theorem authorize_before_nonce_preserves_nonces {ctx authenticate address args} {before : State Effects}
    (ran : authorizeBeforeNonce ctx authenticate before address args = .ok decision)
    (preserves : ∀ pending request checked, authenticate pending request = .ok checked →
      checked.nonces = pending.nonces) :
    decision.reached.nonces = before.nonces := by
  unfold authorizeBeforeNonce authorizeBeforeNonceWith at ran
  by_cases empty : before.frames.isEmpty = true
  · simp [empty, Bind.bind, Except.bind, throw] at ran
  cases invoker : tryInvoker before address args with
  | some next =>
    simp [empty, invoker, Pure.pure, Except.pure] at ran
    subst decision
    unfold tryInvoker at invoker
    simp only [Bind.bind, Option.bind] at invoker
    repeat' first | contradiction | split at invoker
    all_goals
      simp only [Option.some.injEq] at invoker
      subst next
      rfl
  | none =>
    cases selected : select before.source address
        (!(before.trackers.any fun tracker =>
          tracker.matches before.source address && SourceAccountAuth.blocksNewRoot tracker.matching))
        args before.trackers.zipIdx with
    | none => simp [empty, invoker, selected, throw] at ran
    | some selectedTracker =>
      obtain ⟨index, tracker⟩ := selectedTracker
      by_cases verified : tracker.verified = true
      · simp [empty, invoker, selected, verified, Pure.pure, Except.pure] at ran
        subst decision
        rfl
      · cases credential : tracker.grant.credential with
        | source =>
          simp [empty, invoker, selected, verified, credential, Pure.pure, Except.pure] at ran
          subst decision
          rfl
        | address value =>
          cases requested : check ctx value tracker.grant.root with
          | error error =>
            simp [empty, invoker, selected, verified, credential, requested, Bind.bind, Except.bind,
              Except.mapError] at ran
          | ok request =>
            let borrowed := { before with trackers :=
              (before.trackers.set index tracker).set index { tracker with borrowed := true } }
            cases authenticated : authenticate borrowed request with
            | error error =>
              simp [borrowed, verified] at authenticated
              simp [empty, invoker, selected, verified, credential, requested, authenticated,
                Bind.bind, Except.bind, Except.mapError] at ran
            | ok checked =>
              have same := preserves borrowed request checked authenticated
              simp [borrowed, verified] at authenticated
              simp [empty, invoker, selected, verified, credential, requested, authenticated,
                Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure] at ran
              subst decision
              exact same

theorem decision_preserves_present_nonce {ctx} {decision : Decision Effects}
    (finished : decision.finish ctx = .ok after)
    (present : decision.reached.nonces slot = some entry) : after.nonces slot = some entry := by
  cases decision with
  | ready state =>
    cases finished
    exact present
  | consume state index tracker key expiration =>
    cases wrote : AuthNonce.consume ctx.nonceContext ctx.time state.nonces key expiration with
    | error failure => simp [Decision.finish, wrote, Bind.bind, Except.bind] at finished
    | ok nonces =>
      simp [Decision.finish, wrote, Bind.bind, Except.bind, Pure.pure, Except.pure] at finished
      subst after
      exact AuthNonce.consume_preserves_present wrote present

theorem finished_address_writes_nonce {ctx} {state after : State Effects}
    (finished : (Decision.consume state index tracker key expiration).finish ctx = .ok after) :
    after.nonces (ctx.nonceContext.slot .temporary key) =
      some ⟨(), some (max expiration ctx.nonceContext.temporaryMinLiveUntil)⟩ := by
  cases wrote : AuthNonce.consume ctx.nonceContext ctx.time state.nonces key expiration with
  | error failure => simp [Decision.finish, wrote, Bind.bind, Except.bind] at finished
  | ok nonces =>
    simp [Decision.finish, wrote, Bind.bind, Except.bind, Pure.pure, Except.pure] at finished
    subst after
    rw [(AuthNonce.consume_success_entry wrote).2]
    exact Storage.update_slot_same _ _ _

/-- Authorization bookkeeping, including nonce consumption, preserves the
caller's effects whenever the authentication callback preserves them. -/
theorem authorize_preserves_effects {ctx authenticate address args} {before after : State Effects}
    (ran : authorize ctx authenticate before address args = .ok after)
    (preserves : ∀ pending request checked, authenticate pending request = .ok checked →
      checked.effects = pending.effects) :
    after.effects = before.effects := by
  unfold authorize authorizeBeforeNonce authorizeBeforeNonceWith at ran
  by_cases empty : before.frames.isEmpty = true
  · simp [empty, Bind.bind, Except.bind, throw] at ran
  cases invoker : tryInvoker before address args with
  | some next =>
    simp [Decision.finish, Bind.bind, Except.bind, empty, invoker, Pure.pure, Except.pure] at ran
    subst after
    exact tryInvoker_preserves_effects invoker
  | none =>
    cases selected : select before.source address
        (!(before.trackers.any fun tracker =>
          tracker.matches before.source address && SourceAccountAuth.blocksNewRoot tracker.matching))
        args before.trackers.zipIdx with
    | none => simp [Bind.bind, Except.bind, empty, invoker, selected, throw] at ran
    | some selectedTracker =>
      obtain ⟨index, tracker⟩ := selectedTracker
      by_cases verified : tracker.verified = true
      · simp [Decision.finish, Bind.bind, Except.bind, empty, invoker, selected, verified, Pure.pure, Except.pure] at ran
        subst after
        rfl
      · cases credential : tracker.grant.credential with
        | source =>
          simp [Decision.finish, Bind.bind, Except.bind, empty, invoker, selected, verified, credential, Pure.pure, Except.pure] at ran
          subst after
          rfl
        | address credentialValue =>
          cases requested : check ctx credentialValue tracker.grant.root with
          | error error =>
            simp [Bind.bind, Except.bind, empty, invoker, selected, verified, credential, requested,
              Except.mapError] at ran
          | ok request =>
            let borrowed := { before with trackers :=
              (before.trackers.set index tracker).set index { tracker with borrowed := true } }
            cases authenticated : authenticate borrowed request with
            | error error =>
              simp [borrowed, verified] at authenticated
              simp [Bind.bind, Except.bind, empty, invoker, selected, verified, credential, requested, authenticated,
                Except.mapError] at ran
            | ok checked =>
              have preservesEffects := preserves borrowed request checked authenticated
              simp [borrowed, verified] at authenticated
              cases nonces : AuthNonce.consume ctx.nonceContext ctx.time checked.nonces
                  ⟨credentialValue.address, credentialValue.nonce⟩ credentialValue.expiration with
              | error error =>
                simp [Decision.finish, Bind.bind, Except.bind, empty, invoker, selected, verified, credential, requested, authenticated,
                  nonces, Except.mapError, Pure.pure, Except.pure] at ran
              | ok updated =>
                simp [Decision.finish, Bind.bind, Except.bind, empty, invoker, selected, verified, credential, requested, authenticated,
                  nonces, Except.mapError, Pure.pure, Except.pure] at ran
                subst after
                exact preservesEffects

end SorobanLean.Host.SignedAuthorization
