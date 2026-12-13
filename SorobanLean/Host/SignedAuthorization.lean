import SorobanLean.Host.AuthPayload
import SorobanLean.Host.AuthNonce
import SorobanLean.Host.ClassicAccountAuth
import SorobanLean.Host.CreationAuth
import SorobanLean.Host.SymbolCodec

namespace SorobanLean.Host.SignedAuthorization

abbrev Value := RuntimeVal
abbrev Invocation := Auth.Invocation Value

inductive PayloadVersion where | legacy | withAddress

structure AddressCredential where
  address : StrKey.Address
  version : PayloadVersion
  nonce : BitVec 64
  expiration : UInt32
  signature : Value
  signers : Option (List DelegatedAccountAuth.Signer) := none

inductive Credential where | source | address (credential : AddressCredential)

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

/-- Effects are the caller's ledger and runtime state, captured together with nonce
    writes, verification, and invocation consumption. -/
structure State (Effects : Type u) where
  source : SourceAccountAuth.Account
  frames : List Invocation
  trackers : List Tracker
  nonces : AuthNonce.State
  effects : Effects
  invokerTrackers : InvokerAuth.TrackerSet := []

def State.withEffects (state : State Before) (effects : After) : State After :=
  ⟨state.source, state.frames, state.trackers, state.nonces, effects, state.invokerTrackers⟩

def invalidAction : HostError := Auth.invalidAction
def internalError : HostError := Auth.internalError

private def inertInvocation : Invocation :=
  ⟨0, Auth.creationFrameMarker ++ Auth.creationFrameMarker, []⟩

private def matchingInvocation : AuthPayload.Function → Except HostError Invocation
  | .contract address name arguments => do
    let _ ← SymbolCodec.validateObject name
    let some symbol := String.fromUTF8? name | throw Auth.invalidInput
    match address with
    | .contract id => return ⟨id, symbol, arguments⟩
    | .account _ => return inertInvocation
  | .create request => .ok (request.deployer.elim inertInvocation (CreationAuth.frame request ·))

private def matchingTree : AuthPayload.Invocation → Except HostError (Auth.Tree Value)
  | .node function children => do
    let inv ← matchingInvocation function
    let sub ← children.attach.mapM fun ⟨c, _⟩ => matchingTree c
    return .node inv sub
termination_by invocation => sizeOf invocation
decreasing_by simp_wf; exact Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (by assumption)) (by omega)

def State.ofGrants (source : SourceAccountAuth.Account) (grants : List Grant)
    (nonces : AuthNonce.State) (effects : Effects) : Except HostError (State Effects) := do
  let trackers ← grants.mapM fun grant => do
    if let .address credential := grant.credential then
      if let some signers := credential.signers then
        let .withAddress := credential.version | throw Auth.invalidInput
        let _ ← (DelegatedAccountAuth.Tracker.ofSigners signers).mapError
          DelegatedAccountAuth.Error.toHostError
    return { grant, matching := { root := ← matchingTree grant.root } : Tracker }
  return { source, frames := [], trackers, nonces, effects }

def State.pushFrame (state : State Effects) (invocation : Invocation) : State Effects :=
  { state with
    frames := invocation :: state.frames
    trackers := state.trackers.map fun t =>
      if t.borrowed then t else { t with matching := t.matching.push invocation }
    invokerTrackers := InvokerAuth.pushTrackers state.invokerTrackers invocation }

def State.popFrame (state : State Effects) : State Effects :=
  { state with
    frames := state.frames.drop 1
    trackers := state.trackers.map fun t =>
      if t.borrowed then t else { t with matching := t.matching.pop }
    invokerTrackers := InvokerAuth.popTrackers state.invokerTrackers }

def State.start (source : SourceAccountAuth.Account) (grants : List Grant)
    (nonces : AuthNonce.State) (effects : Effects) (invocation : Invocation) :
    Except HostError (State Effects) :=
  (State.ofGrants source grants nonces effects).map (·.pushFrame invocation)

def State.afterFailedChild (savepoint : State Effects) : State Effects :=
  { savepoint with invokerTrackers := InvokerAuth.expire savepoint.invokerTrackers }

def State.addInvokerGrants (state : State Effects) (trees : List (Auth.Tree Value)) :
    Except HostError (State Effects) :=
  (InvokerAuth.addGrants state.frames state.invokerTrackers trees).elim (.error internalError)
    fun invokerTrackers => .ok { state with invokerTrackers }

structure Check where
  address : StrKey.Address
  payload : ByteArray
  signature : Value
  contexts : List Value
  signers : Option (List DelegatedAccountAuth.Signer)

abbrev Authenticate (Effects : Type u) := State Effects → Check → Except HostError (State Effects)

private def addressValue : StrKey.Address → Value
  | .account key => .address key | .contract hash => .contractAddress hash

private def symbol (name : String) : Value := .symbol name.toUTF8

private def encodeContext : AuthPayload.Function → Except HostError Value
  | .contract address name arguments =>
    .ok (.vector [symbol "Contract", .map [
      (symbol "args", .vector arguments), (symbol "contract", addressValue address),
      (symbol "fn_name", .symbol name)]])
  | .create request => do
    if request.executable = .stellarAsset then throw Auth.invalidInput
    let .fromAddress _ salt := request.preimage | throw Auth.invalidInput
    let fields := [(symbol "executable", ContractCreation.executableValue request.executable),
      (symbol "salt", .bytes (Int256Codec.u256_val_to_be_bytes salt))]
    if request.constructorArgs.isEmpty then
      return .vector [symbol "CreateContractHostFn", .map fields]
    else
      return .vector [symbol "CreateContractWithCtorHostFn",
        .map ((symbol "constructor_args", .vector request.constructorArgs) :: fields)]

private def contexts : AuthPayload.Invocation → Except HostError (List Value)
  | .node function children => do
    let head ← encodeContext function
    let tail ← children.attach.mapM fun ⟨c, _⟩ => contexts c
    return head :: tail.flatten
termination_by invocation => sizeOf invocation
decreasing_by simp_wf; exact Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (by assumption)) (by omega)

def authenticationTrap (trap : HostError) : HostError :=
  if trap.recoveryCode.isSome then invalidAction else trap

def AddressCredential.domain (credential : AddressCredential) : AuthPayload.Domain :=
  match credential.version with | .legacy => .legacy | .withAddress => .withAddress credential.address

private def check (ctx : Context) (credential : AddressCredential)
    (root : AuthPayload.Invocation) : Except HostError Check := do
  let payload ← AuthPayload.digest ctx.network credential.domain credential.nonce credential.expiration root
  return ⟨credential.address, payload, credential.signature, ← contexts root, credential.signers⟩

private def Tracker.matches (tracker : Tracker) (source : SourceAccountAuth.Account)
    (address : StrKey.Address) : Bool :=
  !tracker.borrowed && match tracker.grant.credential with
    | .source => address == .account source | .address cred => address == cred.address

private def select (source : SourceAccountAuth.Account) (address : StrKey.Address)
    (allowRoot : Bool) (args : Auth.Args Value) : List (Tracker × Nat) → Option (Nat × Tracker)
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
  let invokerTrackers ← InvokerAuth.tryAuthorize state.frames state.invokerTrackers who args
  some { state with invokerTrackers }

inductive Decision (Effects : Type u) where
  | ready (state : State Effects)
  | consume (state : State Effects) (index : Nat) (tracker : Tracker)
      (key : AuthNonce.Key) (expiration : UInt32)

def Decision.finish (ctx : Context) : Decision Effects → Except HostError (State Effects)
  | .ready state => .ok state
  | .consume state index tracker key expiration => do
    let nonces ← AuthNonce.consume ctx.nonceContext ctx.time state.nonces key expiration
    return { state with nonces, trackers := state.trackers.set index { tracker with verified := true } }

/-- The first matching entry is decisive. Authentication runs before expiration and nonce checks. -/
def authorizeBeforeNonceWith {m : Type → Type v} [Monad m] [MonadExceptOf HostError m]
    (ctx : Context) (prepare : AddressCredential → AuthPayload.Invocation → Except HostError Check →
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
    (address : StrKey.Address) (args : Auth.Args Value) : Except HostError (Decision Effects) :=
  authorizeBeforeNonceWith ctx (fun _ _ result next => result.mapError authenticationTrap >>= next)
    (fun pending request => (authenticate pending request).mapError authenticationTrap)
    state address args

def authorize (ctx : Context) (authenticate : Authenticate Effects) (state : State Effects)
    (address : StrKey.Address) (args : Auth.Args Value) : Except HostError (State Effects) :=
  authorizeBeforeNonce ctx authenticate state address args >>= Decision.finish ctx

def Decision.reached : Decision Effects → State Effects
  | .ready state | .consume state _ _ _ _ => state

private theorem tryInvoker_eq {state next : State Effects} {address args}
    (h : tryInvoker state address args = some next) :
    ∃ ts, next = { state with invokerTrackers := ts } := by
  cases address with
  | account => simp [tryInvoker] at h
  | contract =>
    simp only [tryInvoker, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ts, _, rfl⟩ := h; exact ⟨ts, rfl⟩

private theorem authorizeBeforeNonce_preserves_proj {ctx authenticate address args}
    {before : State Effects} {decision : Decision Effects} {proj : State Effects → α}
    (hInv : ∀ s t, proj { s with invokerTrackers := t } = proj s)
    (hTrk : ∀ s t, proj { s with trackers := t } = proj s)
    (hAuth : ∀ pending request checked, authenticate pending request = .ok checked →
      proj checked = proj pending)
    (ran : authorizeBeforeNonce ctx authenticate before address args = .ok decision) :
    proj decision.reached = proj before := by
  unfold authorizeBeforeNonce authorizeBeforeNonceWith at ran
  by_cases empty : before.frames.isEmpty = true
  · simp [empty, Bind.bind, Except.bind, throw] at ran
  cases invoker : tryInvoker before address args with
  | some next =>
    simp [empty, invoker, Pure.pure, Except.pure] at ran; subst decision
    obtain ⟨ts, rfl⟩ := tryInvoker_eq invoker; exact hInv before ts
  | none =>
    cases selected : select before.source address (!(before.trackers.any fun t =>
        t.matches before.source address && SourceAccountAuth.blocksNewRoot t.matching))
        args before.trackers.zipIdx with
    | none => simp [empty, invoker, selected, throw] at ran
    | some pair =>
      obtain ⟨index, tracker⟩ := pair
      by_cases verified : tracker.verified = true
      · simp [empty, invoker, selected, verified, Pure.pure, Except.pure] at ran; subst decision; exact hTrk before _
      · cases credential : tracker.grant.credential with
        | source =>
          simp [empty, invoker, selected, verified, credential, Pure.pure, Except.pure] at ran
          subst decision; exact (hTrk _ _).trans (hTrk _ _)
        | address value =>
          cases requested : check ctx value tracker.grant.root with
          | error => simp [empty, invoker, selected, verified, credential, requested,
              Bind.bind, Except.bind, Except.mapError] at ran
          | ok request =>
            let borrowed := { before with trackers :=
              (before.trackers.set index tracker).set index { tracker with borrowed := true } }
            cases authenticated : authenticate borrowed request with
            | error =>
              simp [borrowed, verified] at authenticated
              simp [empty, invoker, selected, verified, credential, requested, authenticated,
                Bind.bind, Except.bind, Except.mapError] at ran
            | ok checked =>
              have same := hAuth borrowed request checked authenticated
              simp [borrowed, verified] at authenticated
              simp [empty, invoker, selected, verified, credential, requested, authenticated,
                Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure] at ran
              subst decision; exact same.trans (hTrk before _)

theorem authorize_before_nonce_preserves_nonces {ctx authenticate address args} {before : State Effects}
    (ran : authorizeBeforeNonce ctx authenticate before address args = .ok decision)
    (preserves : ∀ pending request checked, authenticate pending request = .ok checked →
      checked.nonces = pending.nonces) : decision.reached.nonces = before.nonces :=
  authorizeBeforeNonce_preserves_proj (fun _ _ => rfl) (fun _ _ => rfl) preserves ran

private theorem decision_finish_consume_ok {ctx state index tracker key expiration} {after : State Effects}
    (h : (Decision.consume state index tracker key expiration).finish ctx = .ok after) :
    ∃ nonces, AuthNonce.consume ctx.nonceContext ctx.time state.nonces key expiration = .ok nonces ∧
      after = { state with nonces, trackers := state.trackers.set index { tracker with verified := true } } := by
  cases hw : AuthNonce.consume ctx.nonceContext ctx.time state.nonces key expiration <;>
    simp [Decision.finish, hw, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  exact ⟨_, rfl, h.symm⟩

theorem decision_preserves_present_nonce {ctx} {decision : Decision Effects}
    (finished : decision.finish ctx = .ok after) (present : decision.reached.nonces slot = some entry) :
    after.nonces slot = some entry := by
  cases decision with
  | ready => cases finished; exact present
  | consume state index tracker key expiration =>
    obtain ⟨_, hw, rfl⟩ := decision_finish_consume_ok finished
    exact AuthNonce.consume_preserves_present hw present

theorem finished_address_writes_nonce {ctx} {state after : State Effects}
    (finished : (Decision.consume state index tracker key expiration).finish ctx = .ok after) :
    after.nonces (ctx.nonceContext.slot .temporary key) =
      some ⟨(), some (max expiration ctx.nonceContext.temporaryMinLiveUntil)⟩ := by
  obtain ⟨_, hw, rfl⟩ := decision_finish_consume_ok finished
  rw [(AuthNonce.consume_success_entry hw).2]; exact Storage.update_slot_same _ _ _

private theorem decision_finish_effects {ctx} {decision : Decision Effects} {after : State Effects}
    (finished : decision.finish ctx = .ok after) : after.effects = decision.reached.effects := by
  cases decision with
  | ready => cases finished; rfl
  | consume _ _ _ _ _ => obtain ⟨_, _, rfl⟩ := decision_finish_consume_ok finished; rfl

theorem authorize_preserves_effects {ctx authenticate address args} {before after : State Effects}
    (ran : authorize ctx authenticate before address args = .ok after)
    (preserves : ∀ pending request checked, authenticate pending request = .ok checked →
      checked.effects = pending.effects) : after.effects = before.effects := by
  unfold authorize at ran
  cases hDec : authorizeBeforeNonce ctx authenticate before address args <;>
    simp [hDec, Bind.bind, Except.bind] at ran
  exact (decision_finish_effects ran).trans
    (authorizeBeforeNonce_preserves_proj (fun _ _ => rfl) (fun _ _ => rfl) preserves hDec)

theorem authorize_preserves_frames {ctx authenticate address args} {before after : State Effects}
    (ran : authorize ctx authenticate before address args = .ok after)
    (preserves : ∀ pending request checked, authenticate pending request = .ok checked →
      checked.frames = pending.frames) : after.frames = before.frames := by
  unfold authorize at ran
  cases hDec : authorizeBeforeNonce ctx authenticate before address args <;>
    simp [hDec, Bind.bind, Except.bind] at ran
  have same := authorizeBeforeNonce_preserves_proj (proj := State.frames)
    (fun _ _ => rfl) (fun _ _ => rfl) preserves hDec
  rename_i decision
  cases decision with
  | ready => cases ran; exact same
  | consume _ _ _ _ _ => obtain ⟨_, _, rfl⟩ := decision_finish_consume_ok ran; exact same

theorem ofGrants_account_contract_fn_rejects_invalid_symbol
    (source account : SourceAccountAuth.Account) (badFn : ByteArray)
    (args : List Value) (nonces : AuthNonce.State) (effects : Effects)
    (invalid : SymbolCodec.validateObject badFn = .error (.hostError 8 2)) :
    State.ofGrants source [⟨.source, .node (.contract (.account account) badFn args) []⟩]
      nonces effects = .error (.hostError 8 2) := by
  simp [State.ofGrants, matchingTree, matchingInvocation, invalid, Bind.bind, Except.bind,
    List.mapM, List.mapM.loop]

end SorobanLean.Host.SignedAuthorization
