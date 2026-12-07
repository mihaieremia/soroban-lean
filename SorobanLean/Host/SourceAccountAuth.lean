import SorobanLean.Host.InvokerAuth

namespace SorobanLean.Host.SourceAccountAuth

/-!
Enforcing authorization for authenticated transaction source accounts under Protocol 30.
Contract invokers use direct authorization and separate trackers for descendant calls.
-/

abbrev Account := BitVec 256
abbrev Value := RuntimeVal

inductive Error where
  | internalError
  | invalidAction
  deriving DecidableEq, Repr

def Error.toHostError : Error → HostError
  | .invalidAction => Auth.invalidAction
  | .internalError => .hostError 2 7

structure State where
  source : Account
  frames : List (Auth.Invocation Value)
  trackers : List (Auth.Tracker Value)
  invokerTrackers : InvokerAuth.TrackerSet := []

def State.ofGrants (source : Account) (grants : List (Auth.Tree Value)) : State :=
  { source, frames := [], trackers := grants.map fun tree => { root := tree } }

def State.pushFrame (state : State) (invocation : Auth.Invocation Value) : State :=
  { state with
    frames := invocation :: state.frames
    trackers := state.trackers.map (·.push invocation)
    invokerTrackers := InvokerAuth.pushTrackers state.invokerTrackers invocation }

def State.popFrame (state : State) : State :=
  { state with
    frames := state.frames.drop 1
    trackers := state.trackers.map Auth.Tracker.pop
    invokerTrackers := InvokerAuth.popTrackers state.invokerTrackers }

def State.afterFailedChild (state : State) : State :=
  { state with invokerTrackers := InvokerAuth.expire state.invokerTrackers }

def State.addInvokerGrants (state : State) (trees : List (Auth.Tree Value)) : Except Error State :=
  match InvokerAuth.addGrants state.frames state.invokerTrackers trees with
  | none => .error .internalError
  | some invokerTrackers => .ok { state with invokerTrackers }

def authorizeContract (state : State) (who : Auth.ContractId) (args : Auth.Args Value) :
    Except Error State :=
  match state.frames with
  | [] => .error .internalError
  | _ :: _ =>
    match InvokerAuth.tryAuthorize state.frames state.invokerTrackers who args with
    | some invokerTrackers => .ok { state with invokerTrackers }
    | none => .error .invalidAction

theorem addInvokerGrants_appends (state : State) (current : Auth.Invocation Value)
    (ancestors : List (Auth.Invocation Value)) (trees : List (Auth.Tree Value))
    (hasFrame : state.frames = current :: ancestors) :
    state.addInvokerGrants trees = .ok { state with
      invokerTrackers := state.invokerTrackers ++ trees.map (InvokerAuth.Tracker.start current.contract) } := by
  simp [State.addInvokerGrants, InvokerAuth.addGrants, hasFrame]

theorem pop_pushed_frame_expires_pending_grants (state : State) (invocation : Auth.Invocation Value) :
    (state.pushFrame invocation).popFrame = state.afterFailedChild := by
  simp [State.pushFrame, State.popFrame, State.afterFailedChild, List.map_map, Function.comp_def,
    InvokerAuth.popTrackers_pushTrackers]

theorem authorizeContract_uses_grant {state next : State} {who : Auth.ContractId}
    {args : Auth.Args Value} {current invoker : Auth.Invocation Value}
    {ancestors : List (Auth.Invocation Value)}
    (frames : state.frames = current :: invoker :: ancestors) (indirect : invoker.contract ≠ who)
    (success : authorizeContract state who args = .ok next) :
    ∃ before selected after path consumed,
      state.invokerTrackers = before ++ selected :: after ∧
      next = { state with invokerTrackers := before ++ consumed :: after } ∧
      selected.tryMatch current.contractFrame? who args = some (path, consumed) ∧
      ∀ skipped ∈ before, skipped.tryMatch current.contractFrame? who args = none := by
  have notDirect : (invoker.isContractCall && invoker.contract == who) = false := by simp [indirect]
  cases selected : InvokerAuth.consumeFirst current.contractFrame? who args state.invokerTrackers with
  | none => simp [authorizeContract, InvokerAuth.tryAuthorize, frames, notDirect, selected] at success
  | some trackers =>
    simp only [authorizeContract, InvokerAuth.tryAuthorize, frames, notDirect, selected,
      Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at success
    obtain ⟨before, matched, after, path, consumed, old, rfl, matchFound, skipped⟩ :=
      InvokerAuth.consumeFirst_success selected
    exact ⟨before, matched, after, path, consumed, old, by simpa [frames] using success.symm, matchFound, skipped⟩

theorem authorizeContract_indirect_create_self_auth
    (state : State) (deployer : Auth.ContractId) (current invoker : Auth.Invocation Value)
    (ancestors : List (Auth.Invocation Value)) (tracker : InvokerAuth.Tracker)
    (args : Auth.Args Value) (path : Auth.Path) (nextInvocation : Auth.Tracker Value)
    (frames : state.frames = current :: invoker :: ancestors) (creationFrame : current.isContractCall = false)
    (indirect : invoker.contract ≠ deployer) (grantorEq : tracker.grantor = deployer)
    (singleTracker : state.invokerTrackers = [tracker])
    (matched : tracker.invocation.extendMatch true args = some (path, nextInvocation)) :
    authorizeContract state deployer args =
      .ok { state with invokerTrackers := [{ tracker with invocation := nextInvocation }] } := by
  have hcf : current.contractFrame? = none := by simp [Auth.Invocation.contractFrame?, creationFrame]
  simp [authorizeContract, InvokerAuth.tryAuthorize, frames, indirect, hcf, InvokerAuth.consumeFirst,
    Auth.consumeFirst, singleTracker,
    InvokerAuth.Tracker.none_current_can_match tracker deployer args path nextInvocation grantorEq matched]

theorem authorizeContract_direct_contract_skips_own_trackers
    (state : State) (deployer : Auth.ContractId) (current invoker : Auth.Invocation Value)
    (ancestors : List (Auth.Invocation Value)) (tracker : InvokerAuth.Tracker)
    (args : Auth.Args Value) (frames : state.frames = current :: invoker :: ancestors)
    (contractFrame : current.isContractCall = true) (sameContract : current.contract = deployer)
    (indirect : invoker.contract ≠ deployer) (grantorEq : tracker.grantor = deployer)
    (singleTracker : state.invokerTrackers = [tracker]) :
    authorizeContract state deployer args = .error .invalidAction := by
  have hcf : current.contractFrame? = some deployer := by
    simp [Auth.Invocation.contractFrame?, contractFrame, sameContract]
  have skip : tracker.tryMatch (some deployer) deployer args = none := by
    simpa [grantorEq] using InvokerAuth.Tracker.self_grant_cannot_match tracker args
  simp [authorizeContract, InvokerAuth.tryAuthorize, frames, indirect, hcf,
    InvokerAuth.consumeFirst, Auth.consumeFirst, singleTracker, skip]

def State.start (source : Account) (invocation : Auth.Invocation Value)
    (grants : List (Auth.Tree Value)) : State :=
  (State.ofGrants source grants).pushFrame invocation

def blocksNewRoot (tracker : Auth.Tracker Value) : Bool :=
  (tracker.frames.any fun frame => frame.matched == some []) &&
    !(tracker.frames.head?.any fun frame => frame.matched.isSome)

def allowNewRoot (trackers : List (Auth.Tracker Value)) : Bool :=
  !(trackers.any blocksNewRoot)

def consumeFirst (allowRoot : Bool) (args : Auth.Args Value) :
    List (Auth.Tracker Value) → Option (List (Auth.Tracker Value)) :=
  Auth.consumeFirst (·.extendMatch allowRoot args)

def authorize (state : State) (who : Account) (args : Auth.Args Value) : Except Error State :=
  if state.frames.isEmpty then .error .internalError
  else if who ≠ state.source then .error .invalidAction
  else match consumeFirst (allowNewRoot state.trackers) args state.trackers with
    | some trackers => .ok { state with trackers }
    | none => .error .invalidAction

theorem authorize_wrong_source {state : State} {who : Account} {args : Auth.Args Value}
    (inFrame : state.frames ≠ []) (wrong : who ≠ state.source) :
    authorize state who args = .error .invalidAction := by
  cases h : state.frames with | nil => exact False.elim (inFrame h) | cons _ _ => simp [authorize, h, wrong]

theorem consumeFirst_success {trackers next : List (Auth.Tracker Value)}
    {allowRoot : Bool} {args : Auth.Args Value}
    (success : consumeFirst allowRoot args trackers = some next) :
    ∃ before selected after path consumed,
      trackers = before ++ selected :: after ∧ next = before ++ consumed :: after ∧
      selected.extendMatch allowRoot args = some (path, consumed) ∧
      ∀ skipped ∈ before, skipped.extendMatch allowRoot args = none :=
  Auth.consumeFirst_success success

theorem authorize_consumes_first {state next : State} {who : Account} {args : Auth.Args Value}
    (success : authorize state who args = .ok next) :
    who = state.source ∧ ∃ before selected after path consumed,
      state.trackers = before ++ selected :: after ∧
      next = { state with trackers := before ++ consumed :: after } ∧
      selected.extendMatch (allowNewRoot state.trackers) args = some (path, consumed) ∧
      ∀ skipped ∈ before, skipped.extendMatch (allowNewRoot state.trackers) args = none := by
  cases started : state.frames with
  | nil => simp [authorize, started] at success
  | cons _ _ =>
    by_cases same : who = state.source <;> simp [authorize, started, same] at success
    cases used : consumeFirst (allowNewRoot state.trackers) args state.trackers with
    | none => simp [used] at success
    | some trackers =>
      simp only [used, Except.ok.injEq] at success
      obtain ⟨before, selected, after, path, consumed, old, rfl, matched, skipped⟩ := consumeFirst_success used
      exact ⟨same, before, selected, after, path, consumed, old, success.symm, matched, skipped⟩

def Aligned (state : State) : Prop :=
  ∀ tracker ∈ state.trackers, tracker.frames.map Auth.Frame.invocation = state.frames

theorem start_aligned (source : Account) (invocation : Auth.Invocation Value)
    (grants : List (Auth.Tree Value)) : Aligned (State.start source invocation grants) := by
  simp [Aligned, State.start, State.pushFrame, State.ofGrants, Auth.Tracker.push]

theorem pushFrame_aligned {state : State} (aligned : Aligned state)
    (invocation : Auth.Invocation Value) : Aligned (state.pushFrame invocation) := by
  intro tracker member; obtain ⟨prior, inState, rfl⟩ := List.mem_map.mp member
  simp [State.pushFrame, Auth.Tracker.push, aligned prior inState]

theorem popFrame_aligned {state : State} (aligned : Aligned state) : Aligned state.popFrame := by
  intro tracker member; obtain ⟨prior, inState, rfl⟩ := List.mem_map.mp member
  simpa [State.popFrame, Auth.Tracker.pop, List.map_drop] using congrArg (List.drop 1) (aligned prior inState)

theorem authorize_preserves_alignment {state next : State} {who : Account}
    {args : Auth.Args Value} (aligned : Aligned state) (success : authorize state who args = .ok next) :
    Aligned next := by
  obtain ⟨_, before, selected, after, path, consumed, old, rfl, matched, _⟩ := authorize_consumes_first success
  obtain ⟨_, _, priorFrames, _, rfl⟩ := selected.extendMatch_success matched
  have alignSelected := aligned selected (by simp [old]); rw [priorFrames] at alignSelected
  intro tracker member; simp only [List.mem_append, List.mem_cons] at member
  rcases member with h | rfl | h <;> first | exact alignSelected | exact aligned _ (by simp [old, h])

theorem authorize_binds_current_frame {state next : State} {who : Account}
    {args : Auth.Args Value} (aligned : Aligned state) (success : authorize state who args = .ok next) :
    ∃ invocation path selected node, state.frames.head? = some invocation ∧
      selected ∈ state.trackers ∧ selected.root.lookup path = some node ∧
      node.invocation = invocation.withArgs args := by
  obtain ⟨_, before, selected, after, path, consumed, old, _, matched, _⟩ := authorize_consumes_first success
  obtain ⟨invocation, _, priorFrames, sound, _⟩ := selected.extendMatch_success matched
  obtain ⟨node, found, same⟩ := sound.invocationMatches
  have alignSelected := aligned selected (by simp [old]); rw [priorFrames] at alignSelected
  exact ⟨invocation, path, selected, node, by rw [← alignSelected]; rfl, by simp [old], found, same⟩

theorem authorize_active_root_exclusion {state next : State} {who : Account}
    {args : Auth.Args Value} (blocked : state.trackers.any blocksNewRoot = true)
    (success : authorize state who args = .ok next) :
    ∃ before selected after path consumed,
      state.trackers = before ++ selected :: after ∧ next = { state with trackers := before ++ consumed :: after } ∧
      selected.extendMatch false args = some (path, consumed) ∧ path ≠ [] := by
  obtain ⟨_, before, selected, after, path, consumed, old, updated, matched, _⟩ := authorize_consumes_first success
  rw [show allowNewRoot state.trackers = false by simp [allowNewRoot, blocked]] at matched
  obtain ⟨_, parents, _, sound, _⟩ := selected.extendMatch_success matched
  refine ⟨before, selected, after, path, consumed, old, updated, matched, ?_⟩
  have context := sound.context
  cases ancestor : Auth.nearestMatched parents with
  | none => simp [ancestor] at context
  | some parent =>
    obtain ⟨index, rfl⟩ : ∃ index, path = parent ++ [index] := by simpa [ancestor] using context
    simp

theorem authorize_single_grant (source who : Account) (invocation : Auth.Invocation Value)
    (grant : Auth.Tree Value) (args : Auth.Args Value) :
    authorize (State.start source invocation [grant]) who args =
      if who = source ∧ grant.invocation = invocation.withArgs args then
        .ok ⟨source, [invocation], [⟨grant, [[]], [⟨invocation, some []⟩]⟩], []⟩
      else .error .invalidAction := by
  by_cases same : who = source <;> by_cases permitted : grant.invocation = invocation.withArgs args <;>
    simp [authorize, State.start, State.ofGrants, State.pushFrame, Auth.Tracker.push, allowNewRoot,
      blocksNewRoot, consumeFirst, Auth.consumeFirst, Auth.Tracker.extendMatch, Auth.nearestMatched,
      Auth.select, same, permitted] <;> rfl

theorem repeated_single_grant_denied {source who : Account} {invocation : Auth.Invocation Value}
    {grant : Auth.Tree Value} {args : Auth.Args Value} {next : State}
    (success : authorize (State.start source invocation [grant]) who args = .ok next)
    (laterWho : Account) (laterArgs : Auth.Args Value) :
    authorize next laterWho laterArgs = .error .invalidAction := by
  rw [authorize_single_grant] at success; split at success <;> cases success
  by_cases same : laterWho = source <;> simp [authorize, same, consumeFirst, Auth.consumeFirst, Auth.Tracker.extendMatch]

theorem repeated_two_grants_allowed (source : Account) (invocation : Auth.Invocation Value)
    (firstGrant secondGrant : Auth.Tree Value) (firstArgs secondArgs : Auth.Args Value)
    (firstMatches : firstGrant.invocation = invocation.withArgs firstArgs)
    (secondMatches : secondGrant.invocation = invocation.withArgs secondArgs) :
    ∃ first next,
      authorize (State.start source invocation [firstGrant, secondGrant]) source firstArgs = .ok first ∧
      authorize first source secondArgs = .ok next := by
  refine ⟨⟨source, [invocation], [⟨firstGrant, [[]], [⟨invocation, some []⟩]⟩,
      ⟨secondGrant, [], [⟨invocation, none⟩]⟩], []⟩,
    ⟨source, [invocation], [⟨firstGrant, [[]], [⟨invocation, some []⟩]⟩,
      ⟨secondGrant, [[]], [⟨invocation, some []⟩]⟩], []⟩, ?_, ?_⟩ <;>
    simp [authorize, State.start, State.ofGrants, State.pushFrame, Auth.Tracker.push,
      allowNewRoot, blocksNewRoot, consumeFirst, Auth.consumeFirst, Auth.Tracker.extendMatch,
      Auth.nearestMatched, Auth.select, firstMatches, secondMatches] <;> rfl

end SorobanLean.Host.SourceAccountAuth
