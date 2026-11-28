import Std

namespace SorobanLean.Host.Auth

/-!
This model is the contract-function branch of the Protocol 30
`InvocationTracker` for one selected authorizing address and tracker.
Values are already decoded into a domain whose equality models host comparison.
The enforcing manager supplies the root-matching policy. Authentication, nonces,
delegation, metering, direct invoker authorization, and rollback are separate.
The consumption guarantees apply to committed transitions, where rollback does
not restore a prior tracker snapshot.
-/

abbrev ContractId := BitVec 256
abbrev Path := List Nat

structure Invocation (Value : Type u) where
  contract : ContractId
  function : String
  args : List Value
  deriving DecidableEq, Repr

/-- Authorization trackers also match the creation host frame. Its internal
    discriminator contains a NUL, which cannot be a Soroban function symbol. -/
def creationFrameMarker : String := String.singleton (Char.ofNat 0)

def Invocation.isContractCall (invocation : Invocation Value) : Bool :=
  invocation.function != creationFrameMarker

inductive Args (Value : Type u) where
  | current
  | explicit (values : List Value)
  deriving Repr

/-- Argument projection cannot change the invoking frame's contract or function. -/
def Invocation.withArgs (invocation : Invocation Value) (args : Args Value) : Invocation Value :=
  match args with
  | .current => invocation
  | .explicit values => { invocation with args := values }

@[simp] theorem withArgs_contract (invocation : Invocation Value) (args : Args Value) :
    (invocation.withArgs args).contract = invocation.contract := by
  cases args <;> rfl

@[simp] theorem withArgs_function (invocation : Invocation Value) (args : Args Value) :
    (invocation.withArgs args).function = invocation.function := by
  cases args <;> rfl

inductive Tree (Value : Type u) where
  | node (invocation : Invocation Value) (children : List (Tree Value))

def Tree.invocation : Tree Value → Invocation Value
  | .node invocation _ => invocation

def Tree.children : Tree Value → List (Tree Value)
  | .node _ children => children

/-- Paths are child indices from the root; even equal siblings have distinct paths. -/
def Tree.lookup (tree : Tree Value) (path : Path) : Option (Tree Value) :=
  match path with
  | [] => some tree
  | index :: tail => tree.children[index]?.bind (fun child => child.lookup tail)

theorem Tree.lookup_append (tree : Tree Value) (path extension : Path) :
    tree.lookup (path ++ extension) = (tree.lookup path).bind (·.lookup extension) := by
  induction path generalizing tree with
  | nil => rfl
  | cons index tail ih =>
    simp only [List.cons_append, Tree.lookup]
    cases tree.children[index]? with
    | none => rfl
    | some child => exact ih child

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

/-- Committed frame exit preserves the exhaustion marks on the authorized tree. -/
def Tracker.pop (tracker : Tracker Value) : Tracker Value :=
  { tracker with frames := tracker.frames.drop 1 }

/-- Intervening calls without a match do not add a node to the authorization tree. -/
def nearestMatched (parents : List (Frame Value)) : Option Path :=
  parents.findSome? Frame.matched

theorem nearestMatched_spec (parents : List (Frame Value)) (path : Path) :
    nearestMatched parents = some path ↔
      ∃ intervening frame rest, parents = intervening ++ frame :: rest ∧
        frame.matched = some path ∧
        ∀ skipped, skipped ∈ intervening → skipped.matched = none := by
  exact List.findSome?_eq_some_iff

private def eligibleChild [DecidableEq Value] (consumed : List Path) (parent : Path)
    (request : Invocation Value) (candidate : Tree Value × Nat) : Bool :=
  decide (parent ++ [candidate.2] ∉ consumed ∧ candidate.1.invocation = request)

private def firstFreshChild [DecidableEq Value] (children : List (Tree Value))
    (consumed : List Path) (parent : Path) (request : Invocation Value) : Option (Tree Value × Nat) :=
  children.zipIdx.find? (eligibleChild consumed parent request)

/-- Select the root or the first eligible child of the most recent matched ancestor. -/
def select [DecidableEq Value] (root : Tree Value) (consumed : List Path)
    (parent : Option Path) (allowRoot : Bool) (request : Invocation Value) : Option Path :=
  match parent with
  | none =>
    if allowRoot = true ∧ [] ∉ consumed ∧ root.invocation = request then some [] else none
  | some path => do
    let matchedParent ← root.lookup path
    let (_, index) ← firstFreshChild matchedParent.children consumed path request
    some (path ++ [index])

theorem select_root_iff [DecidableEq Value] (root : Tree Value) (consumed : List Path)
    (allowRoot : Bool) (request : Invocation Value) :
    select root consumed none allowRoot request = some [] ↔
      allowRoot = true ∧ [] ∉ consumed ∧ root.invocation = request := by
  by_cases eligible : allowRoot = true ∧ [] ∉ consumed ∧ root.invocation = request
  · simp [select, eligible]
  · simp [select, eligible]

/-- The result exposes the selected path and updates only its exhaustion mark and the current frame. -/
def Tracker.extendMatch [DecidableEq Value] (tracker : Tracker Value) (allowRoot : Bool)
    (args : Args Value) : Option (Path × Tracker Value) :=
  match tracker.frames with
  | ⟨invocation, none⟩ :: parents =>
    (select tracker.root tracker.consumed (nearestMatched parents) allowRoot (invocation.withArgs args)).map
      (fun path => (path, { tracker with
        consumed := path :: tracker.consumed
        frames := ⟨invocation, some path⟩ :: parents }))
  | _ => none

private theorem firstFreshChild_sound [DecidableEq Value] {children : List (Tree Value)}
    {consumed : List Path} {parent : Path} {request : Invocation Value}
    {child : Tree Value} {index : Nat}
    (h : firstFreshChild children consumed parent request = some (child, index)) :
    children[index]? = some child ∧ parent ++ [index] ∉ consumed ∧ child.invocation = request := by
  have fromZip := List.mem_zipIdx (List.mem_of_find?_eq_some h)
  have inBounds : index < children.length := by simpa using fromZip.2.1
  have childEq : child = children[index] := by simpa using fromZip.2.2
  have eligible := List.find?_some h
  have eligibleFields : parent ++ [index] ∉ consumed ∧ child.invocation = request := by
    simpa [eligibleChild] using eligible
  exact ⟨List.getElem?_eq_some_iff.mpr ⟨inBounds, childEq.symm⟩, eligibleFields⟩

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
    simp only [select] at h
    split at h
    · rename_i allowed
      have pathRoot : path = [] := (Option.some.inj h).symm
      subst path
      exact ⟨allowed.2.1, ⟨root, rfl, allowed.2.2⟩, ⟨rfl, allowed.1⟩⟩
    · simp at h
  | some parent =>
    cases found : root.lookup parent with
    | none => simp [select, found] at h
    | some parentNode =>
      cases childFound : firstFreshChild parentNode.children consumed parent request with
      | none => simp [select, found, childFound] at h
      | some child =>
        rcases child with ⟨node, index⟩
        have pathChild : parent ++ [index] = path := by simpa [select, found, childFound] using h
        subst path
        obtain ⟨atIndex, fresh, sameInvocation⟩ := firstFreshChild_sound childFound
        refine ⟨fresh, ⟨node, ?_, sameInvocation⟩, ⟨index, rfl⟩⟩
        simp [Tree.lookup_append, found, Tree.lookup, atIndex]


private theorem firstFreshChild_priority [DecidableEq Value]
    {children : List (Tree Value)} {consumed : List Path} {parent : Path}
    {request : Invocation Value} {child : Tree Value} {index : Nat}
    (h : firstFreshChild children consumed parent request = some (child, index))
    (earlier : Nat) (earlierNode : Tree Value) (before : earlier < index)
    (found : children[earlier]? = some earlierNode) :
    parent ++ [earlier] ∈ consumed ∨ earlierNode.invocation ≠ request := by
  obtain ⟨_, chosenIndex, chosenBound, pairEq, skipped⟩ := List.find?_eq_some_iff_getElem.mp h
  have sameIndex : chosenIndex = index := by
    rw [List.getElem_zipIdx chosenBound] at pairEq
    simpa using congrArg Prod.snd pairEq
  subst chosenIndex
  obtain ⟨_, earlierEq⟩ := List.getElem?_eq_some_iff.mp found
  have skippedEarlier := skipped earlier before
  rw [List.getElem_zipIdx (Nat.lt_trans before chosenBound), earlierEq] at skippedEarlier
  by_cases spent : parent ++ [earlier] ∈ consumed
  · exact .inl spent
  · exact .inr (by simpa [eligibleChild, spent] using skippedEarlier)

/-- Successful child selection skips only earlier children that are spent or do not match. -/
theorem select_child_priority [DecidableEq Value] {root : Tree Value} {consumed : List Path}
    {parent : Path} {allowRoot : Bool} {request : Invocation Value} {index : Nat}
    (h : select root consumed (some parent) allowRoot request = some (parent ++ [index])) :
    ∃ parentNode, root.lookup parent = some parentNode ∧
      ∀ earlier earlierNode, earlier < index → parentNode.children[earlier]? = some earlierNode →
        parent ++ [earlier] ∈ consumed ∨ earlierNode.invocation ≠ request := by
  cases found : root.lookup parent with
  | none => simp [select, found] at h
  | some parentNode =>
    cases childFound : firstFreshChild parentNode.children consumed parent request with
    | none => simp [select, found, childFound] at h
    | some selected =>
      rcases selected with ⟨child, childIndex⟩
      have sameIndex : childIndex = index := by simpa [select, found, childFound] using h
      subst childIndex
      exact ⟨parentNode, rfl, firstFreshChild_priority childFound⟩

theorem Tracker.extendMatch_success [DecidableEq Value]

    {tracker next : Tracker Value} {allowRoot : Bool} {args : Args Value} {path : Path}
    (h : tracker.extendMatch allowRoot args = some (path, next)) :
    ∃ invocation parents,
      tracker.frames = ⟨invocation, none⟩ :: parents ∧
      Selected tracker.root tracker.consumed (nearestMatched parents) allowRoot
        (invocation.withArgs args) path ∧
      next = { tracker with
        consumed := path :: tracker.consumed
        frames := ⟨invocation, some path⟩ :: parents } := by
  cases fs : tracker.frames with
  | nil => simp [Tracker.extendMatch, fs] at h
  | cons frame parents =>
    rcases frame with ⟨invocation, matched⟩
    cases matched
    · simp only [Tracker.extendMatch, fs] at h
      obtain ⟨selected, chosen, same⟩ := Option.map_eq_some_iff.mp h
      cases same
      exact ⟨invocation, parents, rfl, select_sound chosen, rfl⟩
    · simp [Tracker.extendMatch, fs] at h

theorem Tracker.extendMatch_preserves_consumption [DecidableEq Value]
    {tracker next : Tracker Value} {allowRoot : Bool} {args : Args Value} {path prior : Path}
    (h : tracker.extendMatch allowRoot args = some (path, next)) :
    path ∈ next.consumed ∧ (prior ∈ tracker.consumed → prior ∈ next.consumed) := by
  obtain ⟨_, _, _, _, rfl⟩ := tracker.extendMatch_success h
  exact ⟨List.mem_cons_self, List.mem_cons_of_mem path⟩

theorem Tracker.consumed_never_matches [DecidableEq Value]
    {tracker next : Tracker Value} {allowRoot : Bool} {args : Args Value} {path : Path}
    (h : path ∈ tracker.consumed) : tracker.extendMatch allowRoot args ≠ some (path, next) := by
  intro success
  obtain ⟨_, _, _, selected, _⟩ := tracker.extendMatch_success success
  exact selected.fresh h

theorem Tracker.matched_frame_rejects [DecidableEq Value]
    {tracker : Tracker Value} {invocation : Invocation Value} {parents : List (Frame Value)}
    {path : Path} {allowRoot : Bool} {args : Args Value}
    (h : tracker.frames = ⟨invocation, some path⟩ :: parents) :
    tracker.extendMatch allowRoot args = none := by
  simp [Tracker.extendMatch, h]

theorem Tracker.extendMatch_frame_identity [DecidableEq Value]
    {tracker next : Tracker Value} {allowRoot : Bool} {args : Args Value} {path : Path}
    (h : tracker.extendMatch allowRoot args = some (path, next)) :
    ∃ invocation parents node,
      tracker.frames = ⟨invocation, none⟩ :: parents ∧
      tracker.root.lookup path = some node ∧
      node.invocation.contract = invocation.contract ∧
      node.invocation.function = invocation.function ∧
      node.invocation.args = (invocation.withArgs args).args := by
  obtain ⟨invocation, parents, frames, selected, _⟩ := tracker.extendMatch_success h
  obtain ⟨node, atPath, same⟩ := selected.invocationMatches
  exact ⟨invocation, parents, node, frames, atPath, by rw [same, withArgs_contract],
    by rw [same, withArgs_function], by rw [same]⟩

/-- Only ordinary frame transitions and successful matches participate in this trace. -/
inductive CommittedStep [DecidableEq Value] : Tracker Value → Tracker Value → Prop where
  | push (tracker : Tracker Value) (invocation : Invocation Value) :
    CommittedStep tracker (tracker.push invocation)
  | pop (tracker : Tracker Value) : CommittedStep tracker tracker.pop
  | authorization (tracker next : Tracker Value) (allowRoot : Bool) (args : Args Value) (path : Path)
      (h : tracker.extendMatch allowRoot args = some (path, next)) :
    CommittedStep tracker next

inductive CommittedTrace [DecidableEq Value] : Tracker Value → Tracker Value → Prop where
  | refl (tracker : Tracker Value) : CommittedTrace tracker tracker
  | step {initial middle next : Tracker Value}
      (prior : CommittedTrace initial middle) (last : CommittedStep middle next) :
    CommittedTrace initial next

theorem CommittedStep.preserves [DecidableEq Value] {tracker next : Tracker Value}
    (step : CommittedStep tracker next) {path : Path} (h : path ∈ tracker.consumed) :
    path ∈ next.consumed := by
  cases step with
  | push => exact h
  | pop => exact h
  | authorization _ _ _ _ success => exact (Tracker.extendMatch_preserves_consumption success).2 h

theorem CommittedTrace.preserves [DecidableEq Value] {tracker next : Tracker Value}
    (trace : CommittedTrace tracker next) {path : Path} (h : path ∈ tracker.consumed) :
    path ∈ next.consumed := by
  induction trace with
  | refl => exact h
  | step _ last ih => exact last.preserves ih

theorem CommittedTrace.match_cannot_be_reused [DecidableEq Value]
    {initial matched later next : Tracker Value} {path : Path}
    {firstRoot laterRoot : Bool} {firstArgs laterArgs : Args Value}
    (matchedPath : initial.extendMatch firstRoot firstArgs = some (path, matched))
    (trace : CommittedTrace matched later) :
    later.extendMatch laterRoot laterArgs ≠ some (path, next) :=
  later.consumed_never_matches
    (trace.preserves (Tracker.extendMatch_preserves_consumption (prior := path) matchedPath).1)

/-- A fresh authorized child with the requested invocation guarantees a match in its parent context. -/
theorem select_child_when_eligible [DecidableEq Value] {root : Tree Value} {consumed : List Path}
    {parent : Path} {allowRoot : Bool} {request : Invocation Value} {index : Nat}
    {parentNode child : Tree Value}
    (foundParent : root.lookup parent = some parentNode)
    (foundChild : parentNode.children[index]? = some child)
    (fresh : parent ++ [index] ∉ consumed) (same : child.invocation = request) :
    ∃ path, select root consumed (some parent) allowRoot request = some path := by
  cases chosen : firstFreshChild parentNode.children consumed parent request with
  | none =>
    have inZipped : parentNode.children.zipIdx[index]? = some (child, index) := by
      simp [List.getElem?_zipIdx, foundChild]
    have inList := List.mem_of_getElem? inZipped
    have eligible : eligibleChild consumed parent request (child, index) = true := by
      simp [eligibleChild, fresh, same]
    exact False.elim (List.find?_eq_none.mp chosen (child, index) inList eligible)
  | some candidate =>
    rcases candidate with ⟨node, childIndex⟩
    exact ⟨parent ++ [childIndex], by simp [select, foundParent, chosen]⟩

private def authRoot : Invocation Nat := ⟨1#256, "entry", []⟩
private def authChild : Invocation Nat := ⟨2#256, "action", [7]⟩
private def authIntermediate : Invocation Nat := ⟨3#256, "relay", []⟩

private def exampleTracker : Tracker Nat :=
  ⟨.node authRoot [.node authChild [], .node authChild []], [], []⟩

-- An unmatched relay does not add an authorization-tree node. Identical siblings are spent in order.
#guard (do
  let (_, root) ← (exampleTracker.push authRoot).extendMatch true .current
  let relay := root.push authIntermediate
  let (first, afterFirst) ← (relay.push authChild).extendMatch false .current
  let (second, afterSecond) ← (afterFirst.pop.push authChild).extendMatch false .current
  let third := (afterSecond.pop.push authChild).extendMatch false .current
  pure (first, second, third.isNone)) == some ([0], [1], true)

-- Explicit arguments can change the argument list, never the contract identity.
#guard (do
  let (_, root) ← (exampleTracker.push authRoot).extendMatch true .current
  let wrongArgs := root.push { authChild with args := [8] }
  let wrongContract := root.push { authChild with contract := 3#256 }
  pure ((wrongArgs.extendMatch false .current).isNone,
    (wrongArgs.extendMatch false (.explicit [7])).isSome,
    (wrongContract.extendMatch false (.explicit [7])).isNone)) == some (true, true, true)

end SorobanLean.Host.Auth
