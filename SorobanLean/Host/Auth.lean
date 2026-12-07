import SorobanLean.Host.Error

namespace SorobanLean.Host.Auth

/-!
Contract-function branch of the Protocol 30 `InvocationTracker` for one selected
authorizing address and tracker. Values are decoded into a domain whose equality
models host comparison; the enforcing manager supplies root-matching policy.
-/

abbrev ContractId := BitVec 256
abbrev Path := List Nat

def invalidInput : HostError := .hostError 9 2
def invalidAction : HostError := HostError.invalidAction
def internalError : HostError := HostError.internalError

structure Invocation (Value : Type u) where
  contract : ContractId
  function : String
  args : List Value
  deriving DecidableEq, Repr

/-- Creation host frames use a NUL discriminator that cannot collide with Soroban symbols. -/
def creationFrameMarker : String := String.singleton (Char.ofNat 0)

def Invocation.isContractCall (invocation : Invocation Value) : Bool :=
  invocation.function != creationFrameMarker

def Invocation.contractFrame? (invocation : Invocation Value) : Option ContractId :=
  if invocation.isContractCall then some invocation.contract else none

inductive Args (Value : Type u) where | current | explicit (values : List Value) deriving Repr

def Invocation.withArgs (invocation : Invocation Value) : Args Value → Invocation Value
  | .current => invocation
  | .explicit values => { invocation with args := values }

@[simp] theorem withArgs_contract (invocation : Invocation Value) (args : Args Value) :
    (invocation.withArgs args).contract = invocation.contract := by cases args <;> rfl

@[simp] theorem withArgs_function (invocation : Invocation Value) (args : Args Value) :
    (invocation.withArgs args).function = invocation.function := by cases args <;> rfl

inductive Tree (Value : Type u) where
  | node (invocation : Invocation Value) (children : List (Tree Value))

def Tree.invocation : Tree Value → Invocation Value | .node inv _ => inv
def Tree.children : Tree Value → List (Tree Value) | .node _ cs => cs

def Tree.lookup (tree : Tree Value) : Path → Option (Tree Value)
  | [] => some tree
  | index :: tail => tree.children[index]?.bind (·.lookup tail)

theorem Tree.lookup_append (tree : Tree Value) (path extension : Path) :
    tree.lookup (path ++ extension) = (tree.lookup path).bind (·.lookup extension) := by
  induction path generalizing tree with
  | nil => rfl
  | cons index tail ih => simp only [List.cons_append, Tree.lookup]; cases tree.children[index]? <;> simp [ih]

structure Frame (Value : Type u) where
  invocation : Invocation Value
  matched : Option Path
  deriving Repr

structure Tracker (Value : Type u) where
  root : Tree Value
  consumed : List Path := []
  frames : List (Frame Value) := []

def Tracker.push (tracker : Tracker Value) (invocation : Invocation Value) : Tracker Value :=
  { tracker with frames := ⟨invocation, none⟩ :: tracker.frames }

def Tracker.pop (tracker : Tracker Value) : Tracker Value :=
  { tracker with frames := tracker.frames.drop 1 }

@[simp] theorem Tracker.pop_push (tracker : Tracker Value) (invocation : Invocation Value) :
    (tracker.push invocation).pop = tracker := by cases tracker; rfl

def nearestMatched (parents : List (Frame Value)) : Option Path := parents.findSome? Frame.matched

theorem nearestMatched_spec (parents : List (Frame Value)) (path : Path) :
    nearestMatched parents = some path ↔
      ∃ intervening frame rest, parents = intervening ++ frame :: rest ∧
        frame.matched = some path ∧ ∀ skipped ∈ intervening, skipped.matched = none :=
  List.findSome?_eq_some_iff

private def eligibleChild [DecidableEq Value] (consumed : List Path) (parent : Path)
    (request : Invocation Value) (candidate : Tree Value × Nat) : Bool :=
  decide (parent ++ [candidate.2] ∉ consumed ∧ candidate.1.invocation = request)

private def firstFreshChild [DecidableEq Value] (children : List (Tree Value))
    (consumed : List Path) (parent : Path) (request : Invocation Value) : Option (Tree Value × Nat) :=
  children.zipIdx.find? (eligibleChild consumed parent request)

def select [DecidableEq Value] (root : Tree Value) (consumed : List Path)
    (parent : Option Path) (allowRoot : Bool) (request : Invocation Value) : Option Path :=
  match parent with
  | none => if allowRoot = true ∧ [] ∉ consumed ∧ root.invocation = request then some [] else none
  | some path => do
    let matchedParent ← root.lookup path
    let (_, index) ← firstFreshChild matchedParent.children consumed path request
    some (path ++ [index])

theorem select_root_iff [DecidableEq Value] (root : Tree Value) (consumed : List Path)
    (allowRoot : Bool) (request : Invocation Value) :
    select root consumed none allowRoot request = some [] ↔ allowRoot = true ∧ [] ∉ consumed ∧ root.invocation = request := by
  by_cases h : allowRoot = true ∧ [] ∉ consumed ∧ root.invocation = request <;> simp [select, h]

def Tracker.extendMatch [DecidableEq Value] (tracker : Tracker Value) (allowRoot : Bool)
    (args : Args Value) : Option (Path × Tracker Value) :=
  match tracker.frames with
  | ⟨invocation, none⟩ :: parents =>
    (select tracker.root tracker.consumed (nearestMatched parents) allowRoot (invocation.withArgs args)).map
      fun path => (path, { tracker with
        consumed := path :: tracker.consumed
        frames := ⟨invocation, some path⟩ :: parents })
  | _ => none

private theorem firstFreshChild_sound [DecidableEq Value] {children : List (Tree Value)}
    {consumed : List Path} {parent : Path} {request : Invocation Value} {child : Tree Value} {index : Nat}
    (h : firstFreshChild children consumed parent request = some (child, index)) :
    children[index]? = some child ∧ parent ++ [index] ∉ consumed ∧ child.invocation = request := by
  have hz := List.mem_zipIdx (List.mem_of_find?_eq_some h)
  have he := by simpa [eligibleChild] using List.find?_some h
  exact ⟨List.getElem?_eq_some_iff.mpr ⟨by simpa using hz.2.1, (by simpa using hz.2.2 : child = children[index]).symm⟩, he⟩

structure Selected (root : Tree Value) (consumed : List Path) (parent : Option Path)
    (allowRoot : Bool) (request : Invocation Value) (path : Path) : Prop where
  fresh : path ∉ consumed
  invocationMatches : ∃ node, root.lookup path = some node ∧ node.invocation = request
  context : match parent with
    | none => path = [] ∧ allowRoot = true
    | some ancestor => ∃ index, path = ancestor ++ [index]

theorem select_sound [DecidableEq Value] {root : Tree Value} {consumed : List Path}
    {parent : Option Path} {allowRoot : Bool} {request : Invocation Value} {path : Path}
    (h : select root consumed parent allowRoot request = some path) :
    Selected root consumed parent allowRoot request path := by
  cases parent with
  | none =>
    simp only [select] at h; split at h
    · rename_i allowed; cases h; exact ⟨allowed.2.1, ⟨root, rfl, allowed.2.2⟩, rfl, allowed.1⟩
    · simp at h
  | some parent =>
    simp only [select, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨parentNode, found, ⟨node, index⟩, childFound, rfl⟩ := h
    obtain ⟨atIndex, fresh, sameInv⟩ := firstFreshChild_sound childFound
    exact ⟨fresh, ⟨node, by simp [Tree.lookup_append, found, Tree.lookup, atIndex], sameInv⟩, index, rfl⟩

private theorem firstFreshChild_priority [DecidableEq Value]
    {children : List (Tree Value)} {consumed : List Path} {parent : Path}
    {request : Invocation Value} {child : Tree Value} {index : Nat}
    (h : firstFreshChild children consumed parent request = some (child, index))
    (earlier : Nat) (earlierNode : Tree Value) (before : earlier < index)
    (found : children[earlier]? = some earlierNode) :
    parent ++ [earlier] ∈ consumed ∨ earlierNode.invocation ≠ request := by
  obtain ⟨_, chosenIdx, chosenBound, pairEq, skipped⟩ := List.find?_eq_some_iff_getElem.mp h
  rw [List.getElem_zipIdx chosenBound] at pairEq
  have : chosenIdx = index := by simpa using congrArg Prod.snd pairEq
  subst chosenIdx
  obtain ⟨_, earlierEq⟩ := List.getElem?_eq_some_iff.mp found
  have skippedEarlier := skipped earlier before
  rw [List.getElem_zipIdx (Nat.lt_trans before chosenBound), earlierEq] at skippedEarlier
  by_cases spent : parent ++ [earlier] ∈ consumed
  · exact .inl spent
  · exact .inr (by simpa [eligibleChild, spent] using skippedEarlier)

theorem select_child_priority [DecidableEq Value] {root : Tree Value} {consumed : List Path}
    {parent : Path} {allowRoot : Bool} {request : Invocation Value} {index : Nat}
    (h : select root consumed (some parent) allowRoot request = some (parent ++ [index])) :
    ∃ parentNode, root.lookup parent = some parentNode ∧
      ∀ earlier earlierNode, earlier < index → parentNode.children[earlier]? = some earlierNode →
        parent ++ [earlier] ∈ consumed ∨ earlierNode.invocation ≠ request := by
  simp only [select, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨parentNode, found, ⟨_, idx⟩, childFound, hEq⟩ := h
  have : idx = index := by simpa using hEq
  subst idx; exact ⟨parentNode, found, firstFreshChild_priority childFound⟩

theorem Tracker.extendMatch_success [DecidableEq Value]
    {tracker next : Tracker Value} {allowRoot : Bool} {args : Args Value} {path : Path}
    (h : tracker.extendMatch allowRoot args = some (path, next)) :
    ∃ invocation parents, tracker.frames = ⟨invocation, none⟩ :: parents ∧
      Selected tracker.root tracker.consumed (nearestMatched parents) allowRoot (invocation.withArgs args) path ∧
      next = { tracker with consumed := path :: tracker.consumed, frames := ⟨invocation, some path⟩ :: parents } := by
  cases fs : tracker.frames with
  | nil => simp [Tracker.extendMatch, fs] at h
  | cons frame parents =>
    rcases frame with ⟨invocation, _ | _⟩ <;> simp only [Tracker.extendMatch, fs] at h
    · obtain ⟨selected, chosen, eq⟩ := Option.map_eq_some_iff.mp h
      cases eq; exact ⟨invocation, parents, rfl, select_sound chosen, rfl⟩
    · simp at h

theorem Tracker.extendMatch_preserves_consumption [DecidableEq Value]
    {tracker next : Tracker Value} {allowRoot : Bool} {args : Args Value} {path prior : Path}
    (h : tracker.extendMatch allowRoot args = some (path, next)) :
    path ∈ next.consumed ∧ (prior ∈ tracker.consumed → prior ∈ next.consumed) := by
  obtain ⟨_, _, _, _, rfl⟩ := tracker.extendMatch_success h
  exact ⟨List.mem_cons_self, List.mem_cons_of_mem path⟩

theorem Tracker.consumed_never_matches [DecidableEq Value]
    {tracker next : Tracker Value} {allowRoot : Bool} {args : Args Value} {path : Path}
    (h : path ∈ tracker.consumed) : tracker.extendMatch allowRoot args ≠ some (path, next) :=
  fun s => (tracker.extendMatch_success s).choose_spec.choose_spec.2.1.fresh h

theorem Tracker.matched_frame_rejects [DecidableEq Value]
    {tracker : Tracker Value} {invocation : Invocation Value} {parents : List (Frame Value)}
    {path : Path} {allowRoot : Bool} {args : Args Value}
    (h : tracker.frames = ⟨invocation, some path⟩ :: parents) :
    tracker.extendMatch allowRoot args = none := by simp [Tracker.extendMatch, h]

theorem Tracker.extendMatch_frame_identity [DecidableEq Value]
    {tracker next : Tracker Value} {allowRoot : Bool} {args : Args Value} {path : Path}
    (h : tracker.extendMatch allowRoot args = some (path, next)) :
    ∃ invocation parents node, tracker.frames = ⟨invocation, none⟩ :: parents ∧
      tracker.root.lookup path = some node ∧ node.invocation.contract = invocation.contract ∧
      node.invocation.function = invocation.function ∧ node.invocation.args = (invocation.withArgs args).args := by
  obtain ⟨invocation, parents, frames, selected, _⟩ := tracker.extendMatch_success h
  obtain ⟨node, atPath, same⟩ := selected.invocationMatches
  exact ⟨invocation, parents, node, frames, atPath, by simp [same]⟩

/-- Shared first-match consumption across account and invoker trackers. -/
def consumeFirst (step : α → Option (β × α)) : List α → Option (List α)
  | [] => none
  | head :: tail => match step head with
    | some (_, next) => some (next :: tail)
    | none => (consumeFirst step tail).map (head :: ·)

theorem consumeFirst_success {step : α → Option (β × α)} {items next : List α}
    (success : consumeFirst step items = some next) :
    ∃ before selected after val consumed,
      items = before ++ selected :: after ∧ next = before ++ consumed :: after ∧
      step selected = some (val, consumed) ∧ ∀ skipped ∈ before, step skipped = none := by
  induction items generalizing next with
  | nil => simp [consumeFirst] at success
  | cons head tail ih =>
    cases attempt : step head with
    | none =>
      simp only [consumeFirst, attempt, Option.map_eq_some_iff] at success
      obtain ⟨rest, tailOk, rfl⟩ := success
      obtain ⟨before, selected, after, val, consumed, rfl, rfl, matched, skipped⟩ := ih tailOk
      exact ⟨head :: before, selected, after, val, consumed, rfl, rfl, matched, fun x hx =>
        (List.mem_cons.mp hx).elim (· ▸ attempt) (skipped x)⟩
    | some result =>
      simp only [consumeFirst, attempt, Option.some.injEq] at success; subst next
      exact ⟨[], head, tail, result.1, result.2, rfl, rfl, attempt, by simp⟩

inductive CommittedStep [DecidableEq Value] : Tracker Value → Tracker Value → Prop where
  | push (tracker : Tracker Value) (invocation : Invocation Value) : CommittedStep tracker (tracker.push invocation)
  | pop (tracker : Tracker Value) : CommittedStep tracker tracker.pop
  | authorization (tracker next : Tracker Value) (allowRoot : Bool) (args : Args Value) (path : Path)
      (h : tracker.extendMatch allowRoot args = some (path, next)) : CommittedStep tracker next

inductive CommittedTrace [DecidableEq Value] : Tracker Value → Tracker Value → Prop where
  | refl (tracker : Tracker Value) : CommittedTrace tracker tracker
  | step {initial middle next : Tracker Value}
      (prior : CommittedTrace initial middle) (last : CommittedStep middle next) : CommittedTrace initial next

theorem CommittedStep.preserves [DecidableEq Value] {tracker next : Tracker Value}
    (step : CommittedStep tracker next) {path : Path} (h : path ∈ tracker.consumed) : path ∈ next.consumed := by
  cases step with
  | push | pop => exact h
  | authorization _ _ _ _ s => exact (Tracker.extendMatch_preserves_consumption s).2 h

theorem CommittedTrace.preserves [DecidableEq Value] {tracker next : Tracker Value}
    (trace : CommittedTrace tracker next) {path : Path} (h : path ∈ tracker.consumed) : path ∈ next.consumed := by
  induction trace with | refl => exact h | step _ last ih => exact last.preserves ih

theorem CommittedTrace.match_cannot_be_reused [DecidableEq Value]
    {initial matched later next : Tracker Value} {path : Path}
    {firstRoot laterRoot : Bool} {firstArgs laterArgs : Args Value}
    (matchedPath : initial.extendMatch firstRoot firstArgs = some (path, matched))
    (trace : CommittedTrace matched later) : later.extendMatch laterRoot laterArgs ≠ some (path, next) :=
  later.consumed_never_matches (trace.preserves (Tracker.extendMatch_preserves_consumption (prior := path) matchedPath).1)

theorem select_child_when_eligible [DecidableEq Value] {root : Tree Value} {consumed : List Path}
    {parent : Path} {allowRoot : Bool} {request : Invocation Value} {index : Nat}
    {parentNode child : Tree Value} (foundParent : root.lookup parent = some parentNode)
    (foundChild : parentNode.children[index]? = some child)
    (fresh : parent ++ [index] ∉ consumed) (same : child.invocation = request) :
    ∃ path, select root consumed (some parent) allowRoot request = some path := by
  cases chosen : firstFreshChild parentNode.children consumed parent request with
  | none =>
    have inZipped : (child, index) ∈ parentNode.children.zipIdx :=
      List.mem_of_getElem? (i := index) (by simp [List.getElem?_zipIdx, foundChild])
    exact False.elim (List.find?_eq_none.mp chosen (child, index) inZipped (by simp [eligibleChild, fresh, same]))
  | some candidate => exact ⟨parent ++ [candidate.2], by simp [select, foundParent, chosen]⟩

private def exAuthRoot : Invocation Nat := ⟨1#256, "entry", []⟩
private def exAuthChild : Invocation Nat := ⟨2#256, "action", [7]⟩
private def exTracker : Tracker Nat := ⟨.node exAuthRoot [.node exAuthChild [], .node exAuthChild []], [], []⟩

#guard (do
  let (_, root) ← (exTracker.push exAuthRoot).extendMatch true .current
  let (first, a1) ← ((root.push ⟨3#256, "relay", []⟩).push exAuthChild).extendMatch false .current
  let (second, a2) ← (a1.pop.push exAuthChild).extendMatch false .current
  pure (first, second, (a2.pop.push exAuthChild).extendMatch false .current |>.isNone)) == some ([0], [1], true)

#guard (do
  let (_, root) ← (exTracker.push exAuthRoot).extendMatch true .current
  let wrongArgs := root.push { exAuthChild with args := [8] }
  let wrongContract := root.push { exAuthChild with contract := 3#256 }
  pure ((wrongArgs.extendMatch false .current).isNone, (wrongArgs.extendMatch false (.explicit [7])).isSome,
    (wrongContract.extendMatch false (.explicit [7])).isNone)) == some (true, true, true)

end SorobanLean.Host.Auth
