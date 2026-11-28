import SorobanLean.Host.InvokerAuth

namespace SorobanLean.Host.SourceAccountAuth

/-!
Enforcing authorization for already authenticated transaction source accounts
under the pinned Protocol 30 host. The caller supplies decoded contract frames
and authorization trees from SourceAccount credentials. The native host
authenticates the source account at the transaction boundary. Contract invokers
use direct authorization and separate trackers for declared descendant calls.
-/

abbrev Account := BitVec 256

abbrev Value := RuntimeVal

inductive Error where
  | internalError
  | invalidAction
  deriving DecidableEq, Repr

structure State where
  source : Account
  frames : List (Auth.Invocation Value)
  trackers : List (Auth.Tracker Value)
  invokerTrackers : List InvokerAuth.Tracker := []

def State.ofGrants (source : Account) (grants : List (Auth.Tree Value)) : State :=
  { source, frames := [], trackers := grants.map (fun tree => { root := tree }) }

def State.pushFrame (state : State) (invocation : Auth.Invocation Value) : State :=
  { state with
    frames := invocation :: state.frames
    trackers := state.trackers.map (·.push invocation)
    invokerTrackers := state.invokerTrackers.map (·.push invocation) }

def State.popFrame (state : State) : State :=
  { state with
    frames := state.frames.drop 1
    trackers := state.trackers.map Auth.Tracker.pop
    invokerTrackers := InvokerAuth.expire (state.invokerTrackers.map InvokerAuth.Tracker.pop) }

/-- Apply to the pre-child state after a failed invocation that entered its
    authorization frame. Frame-local changes are discarded, but authorization
    declared for that immediate child has reached the end of its scope. -/
def State.afterFailedChild (state : State) : State :=
  { state with invokerTrackers := InvokerAuth.expire state.invokerTrackers }

def State.addInvokerGrants (state : State) (trees : List (Auth.Tree Value)) : Except Error State :=
  match state.frames with
  | [] => .error .internalError
  | current :: _ => .ok {
    state with
    invokerTrackers := state.invokerTrackers ++ trees.map (InvokerAuth.Tracker.start current.contract) }

def authorizeContract (state : State) (who : Auth.ContractId) (args : Auth.Args Value) :
    Except Error State :=
  match state.frames with
  | [] => .error .internalError
  | [_] => .error .invalidAction
  | current :: invoker :: _ =>
    if invoker.isContractCall && invoker.contract == who then .ok state
    else match InvokerAuth.consumeFirst current.contract who args state.invokerTrackers with
      | some trackers => .ok { state with invokerTrackers := trackers }
      | none => .error .invalidAction

theorem addInvokerGrants_appends (state : State) (current : Auth.Invocation Value)
    (ancestors : List (Auth.Invocation Value)) (trees : List (Auth.Tree Value))
    (hasFrame : state.frames = current :: ancestors) :
    state.addInvokerGrants trees = .ok { state with
      invokerTrackers := state.invokerTrackers ++ trees.map (InvokerAuth.Tracker.start current.contract) } := by
  simp [State.addInvokerGrants, hasFrame]

theorem pop_pushed_frame_expires_pending_grants (state : State) (invocation : Auth.Invocation Value) :
    (state.pushFrame invocation).popFrame = state.afterFailedChild := by
  have popAccount (tracker : Auth.Tracker Value) : (tracker.push invocation).pop = tracker := by
    cases tracker
    rfl
  simp [State.pushFrame, State.popFrame, State.afterFailedChild, List.map_map, Function.comp_def,
    popAccount, InvokerAuth.Tracker.pop_push]

theorem authorizeContract_uses_grant {state next : State} {who : Auth.ContractId}
    {args : Auth.Args Value} {current invoker : Auth.Invocation Value}
    {ancestors : List (Auth.Invocation Value)}
    (frames : state.frames = current :: invoker :: ancestors) (indirect : invoker.contract ≠ who)
    (success : authorizeContract state who args = .ok next) :
    ∃ before selected after path consumed,
      state.invokerTrackers = before ++ selected :: after ∧
      next = { state with invokerTrackers := before ++ consumed :: after } ∧
      selected.tryMatch current.contract who args = some (path, consumed) ∧
      ∀ skipped ∈ before, skipped.tryMatch current.contract who args = none := by
  cases selected : InvokerAuth.consumeFirst current.contract who args state.invokerTrackers with
  | none => simp [authorizeContract, frames, indirect, selected] at success
  | some trackers =>
    simp [authorizeContract, frames, indirect, selected] at success
    obtain ⟨before, matched, after, path, consumed, old, rfl, matchFound, skipped⟩ :=
      InvokerAuth.consumeFirst_success selected
    exact ⟨before, matched, after, path, consumed, old, by simpa [frames] using success.symm,
      matchFound, skipped⟩

def State.start (source : Account) (invocation : Auth.Invocation Value)
    (grants : List (Auth.Tree Value)) : State :=
  (State.ofGrants source grants).pushFrame invocation

/-- A tracker is active while its matched root frame remains on the stack.
    A current-frame match does not prevent a separate tracker from matching. -/
def blocksNewRoot (tracker : Auth.Tracker Value) : Bool :=
  (tracker.frames.any fun frame => frame.matched == some []) &&
    !(tracker.frames.head?.any fun frame => frame.matched.isSome)

def allowNewRoot (trackers : List (Auth.Tracker Value)) : Bool :=
  !(trackers.any blocksNewRoot)

/-- Consume the first matching tracker, retaining all other entries in order. -/
def consumeFirst (allowRoot : Bool) (args : Auth.Args Value) :
    List (Auth.Tracker Value) → Option (List (Auth.Tracker Value))
  | [] => none
  | tracker :: remaining =>
    match tracker.extendMatch allowRoot args with
    | some (_, next) => some (next :: remaining)
    | none => (consumeFirst allowRoot args remaining).map (tracker :: ·)

def authorize (state : State) (who : Account) (args : Auth.Args Value) : Except Error State :=
  if state.frames.isEmpty then .error .internalError
  else if who ≠ state.source then .error .invalidAction
  else
    match consumeFirst (allowNewRoot state.trackers) args state.trackers with
    | some trackers => .ok { state with trackers }
    | none => .error .invalidAction

theorem authorize_wrong_source {state : State} {who : Account} {args : Auth.Args Value}
    (inFrame : state.frames ≠ []) (wrong : who ≠ state.source) :
    authorize state who args = .error .invalidAction := by
  cases started : state.frames with
  | nil => exact False.elim (inFrame started)
  | cons _ _ => simp [authorize, started, wrong]

theorem consumeFirst_success {trackers next : List (Auth.Tracker Value)}
    {allowRoot : Bool} {args : Auth.Args Value}
    (success : consumeFirst allowRoot args trackers = some next) :
    ∃ before selected after path consumed,
      trackers = before ++ selected :: after ∧
      next = before ++ consumed :: after ∧
      selected.extendMatch allowRoot args = some (path, consumed) ∧
      ∀ skipped ∈ before, skipped.extendMatch allowRoot args = none := by
  induction trackers generalizing next with
  | nil => simp [consumeFirst] at success
  | cons tracker remaining ih =>
    cases attempt : tracker.extendMatch allowRoot args with
    | none =>
      simp only [consumeFirst, attempt, Option.map_eq_some_iff] at success
      obtain ⟨tail, tailSuccess, rfl⟩ := success
      obtain ⟨before, selected, after, path, consumed, old, next, matched, skipped⟩ := ih tailSuccess
      refine ⟨tracker :: before, selected, after, path, consumed, ?_, ?_, matched, ?_⟩
      · simp [old]
      · simp [next]
      · intro entry member
        rcases List.mem_cons.mp member with rfl | member
        · exact attempt
        · exact skipped entry member
    | some result =>
      obtain ⟨path, consumed⟩ := result
      simp only [consumeFirst, attempt, Option.some.injEq] at success
      subst next
      exact ⟨[], tracker, remaining, path, consumed, rfl, rfl, attempt, by simp⟩

theorem authorize_consumes_first {state next : State} {who : Account} {args : Auth.Args Value}
    (success : authorize state who args = .ok next) :
    who = state.source ∧
    ∃ before selected after path consumed,
      state.trackers = before ++ selected :: after ∧
      next = { state with trackers := before ++ consumed :: after } ∧
      selected.extendMatch (allowNewRoot state.trackers) args = some (path, consumed) ∧
      ∀ skipped ∈ before, skipped.extendMatch (allowNewRoot state.trackers) args = none := by
  cases started : state.frames with
  | nil => simp [authorize, started] at success
  | cons _ _ =>
    by_cases same : who = state.source
    · cases used : consumeFirst (allowNewRoot state.trackers) args state.trackers with
      | none => simp [authorize, started, same, used] at success
      | some trackers =>
        simp [authorize, started, same, used] at success
        obtain ⟨before, selected, after, path, consumed, old, rfl, matched, skipped⟩ :=
          consumeFirst_success used
        exact ⟨same, before, selected, after, path, consumed, old, success.symm, matched, skipped⟩
    · simp [authorize, started, same] at success

def Aligned (state : State) : Prop :=
  ∀ tracker ∈ state.trackers, tracker.frames.map Auth.Frame.invocation = state.frames

theorem start_aligned (source : Account) (invocation : Auth.Invocation Value)
    (grants : List (Auth.Tree Value)) : Aligned (State.start source invocation grants) := by
  simp [Aligned, State.start, State.pushFrame, State.ofGrants, Auth.Tracker.push]

theorem pushFrame_aligned {state : State} (aligned : Aligned state)
    (invocation : Auth.Invocation Value) : Aligned (state.pushFrame invocation) := by
  intro tracker member
  obtain ⟨prior, inState, rfl⟩ := List.mem_map.mp member
  simp [State.pushFrame, Auth.Tracker.push, aligned prior inState]

theorem popFrame_aligned {state : State} (aligned : Aligned state) :
    Aligned state.popFrame := by
  intro tracker member
  obtain ⟨prior, inState, rfl⟩ := List.mem_map.mp member
  simpa [State.popFrame, Auth.Tracker.pop, List.map_drop] using
    congrArg (List.drop 1) (aligned prior inState)

theorem authorize_preserves_alignment {state next : State} {who : Account}
    {args : Auth.Args Value} (aligned : Aligned state)
    (success : authorize state who args = .ok next) : Aligned next := by
  obtain ⟨_, before, selected, after, path, consumed, old, rfl, matched, _⟩ :=
    authorize_consumes_first success
  obtain ⟨invocation, parents, priorFrames, _, rfl⟩ := selected.extendMatch_success matched
  intro tracker member
  have selectedIn : selected ∈ state.trackers := by simp [old]
  have alignSelected := aligned selected selectedIn
  rw [priorFrames] at alignSelected
  simp only [List.mem_append, List.mem_cons] at member
  rcases member with beforeMember | rfl | afterMember
  · exact aligned tracker (by simp [old, beforeMember])
  · exact alignSelected
  · exact aligned tracker (by simp [old, afterMember])

/-- Successful authorization binds the request to the current contract and
    function. Explicit authorization arguments only replace the argument list. -/
theorem authorize_binds_current_frame {state next : State} {who : Account}
    {args : Auth.Args Value} (aligned : Aligned state)
    (success : authorize state who args = .ok next) :
    ∃ invocation path selected node,
      state.frames.head? = some invocation ∧
      selected ∈ state.trackers ∧ selected.root.lookup path = some node ∧
      node.invocation = invocation.withArgs args := by
  obtain ⟨_, before, selected, after, path, consumed, old, _, matched, _⟩ :=
    authorize_consumes_first success
  obtain ⟨invocation, parents, priorFrames, sound, _⟩ := selected.extendMatch_success matched
  have selectedIn : selected ∈ state.trackers := by simp [old]
  obtain ⟨node, found, same⟩ := sound.invocationMatches
  have alignSelected := aligned selected selectedIn
  rw [priorFrames] at alignSelected
  exact ⟨invocation, path, selected, node, by
    rw [← alignSelected]
    rfl, selectedIn, found, same⟩

/-- An unmatched frame in an active tree cannot authorize from an unrelated root. -/
theorem authorize_active_root_exclusion {state next : State} {who : Account}
    {args : Auth.Args Value} (blocked : state.trackers.any blocksNewRoot = true)
    (success : authorize state who args = .ok next) :
    ∃ before selected after path consumed,
      state.trackers = before ++ selected :: after ∧
      next = { state with trackers := before ++ consumed :: after } ∧
      selected.extendMatch false args = some (path, consumed) ∧ path ≠ [] := by
  have rootBlocked : allowNewRoot state.trackers = false := by simp [allowNewRoot, blocked]
  obtain ⟨_, before, selected, after, path, consumed, old, updated, matched, _⟩ :=
    authorize_consumes_first success
  rw [rootBlocked] at matched
  obtain ⟨_, parents, _, sound, _⟩ := selected.extendMatch_success matched
  have context := sound.context
  refine ⟨before, selected, after, path, consumed, old, updated, matched, ?_⟩
  cases ancestor : Auth.nearestMatched parents with
  | none => simp [ancestor] at context
  | some parent =>
    obtain ⟨index, rfl⟩ : ∃ index, path = parent ++ [index] := by
      simpa [ancestor] using context
    simp

theorem authorize_single_grant (source who : Account) (invocation : Auth.Invocation Value)
    (grant : Auth.Tree Value) (args : Auth.Args Value) :
    authorize (State.start source invocation [grant]) who args =
      if who = source ∧ grant.invocation = invocation.withArgs args then
        .ok ⟨source, [invocation], [⟨grant, [[]], [⟨invocation, some []⟩]⟩], []⟩
      else .error .invalidAction := by
  by_cases same : who = source
  · by_cases permitted : grant.invocation = invocation.withArgs args <;>
      simp [authorize, State.start, State.ofGrants, State.pushFrame, Auth.Tracker.push,
        allowNewRoot, blocksNewRoot, consumeFirst, Auth.Tracker.extendMatch, Auth.nearestMatched,
        Auth.select, same, permitted] <;> rfl
  · simp [authorize, State.start, State.ofGrants, State.pushFrame, same]

theorem repeated_single_grant_denied {source who : Account} {invocation : Auth.Invocation Value}
    {grant : Auth.Tree Value} {args : Auth.Args Value} {next : State}
    (success : authorize (State.start source invocation [grant]) who args = .ok next)
    (laterWho : Account) (laterArgs : Auth.Args Value) :
    authorize next laterWho laterArgs = .error .invalidAction := by
  rw [authorize_single_grant] at success
  split at success
  · cases success
    by_cases same : laterWho = source <;>
      simp [authorize, same, consumeFirst, Auth.Tracker.extendMatch]
  · cases success

theorem repeated_two_grants_allowed (source : Account) (invocation : Auth.Invocation Value)
    (firstGrant secondGrant : Auth.Tree Value) (firstArgs secondArgs : Auth.Args Value)
    (firstMatches : firstGrant.invocation = invocation.withArgs firstArgs)
    (secondMatches : secondGrant.invocation = invocation.withArgs secondArgs) :
    ∃ first next,
      authorize (State.start source invocation [firstGrant, secondGrant]) source firstArgs = .ok first ∧
      authorize first source secondArgs = .ok next := by
  let first : State :=
    ⟨source, [invocation], [⟨firstGrant, [[]], [⟨invocation, some []⟩]⟩,
      ⟨secondGrant, [], [⟨invocation, none⟩]⟩], []⟩
  let next : State :=
    ⟨source, [invocation], [⟨firstGrant, [[]], [⟨invocation, some []⟩]⟩,
      ⟨secondGrant, [[]], [⟨invocation, some []⟩]⟩], []⟩
  refine ⟨first, next, ?_, ?_⟩
  · simp [authorize, State.start, State.ofGrants, State.pushFrame, Auth.Tracker.push, first, allowNewRoot,
      blocksNewRoot, consumeFirst, Auth.Tracker.extendMatch, Auth.nearestMatched, Auth.select,
      firstMatches] <;> rfl
  · simp [authorize, first, next, allowNewRoot, blocksNewRoot, consumeFirst, Auth.Tracker.extendMatch,
      Auth.nearestMatched, Auth.select, secondMatches] <;> rfl

end SorobanLean.Host.SourceAccountAuth
