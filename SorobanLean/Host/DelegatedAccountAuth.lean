import SorobanLean.Host.Auth
import SorobanLean.Host.ValueOrder

namespace SorobanLean.Host.DelegatedAccountAuth

/-!
Protocol 30 delegation over decoded credentials. The native host stores an
exhaustion bit in each signer node. Here the tree stays immutable and a list
of exhausted index paths records those bits. The active path corresponds to
the native delegated match stack.

Signature payload construction, XDR decoding, resource failures, classic
signature verification and execution of account WASM are separate boundaries.
-/

inductive Error where
  | contextInternal
  | contextInvalidAction
  | authInternal
  | authInvalidInput
  | objectInternal
  deriving DecidableEq, Repr

inductive Context where
  | checkAuth
  | contract
  | hostFunction
  | stellarAssetContract
  | absent
  deriving DecidableEq, Repr

def Context.requireCheckAuth : Context → Except Error Unit
  | .checkAuth => .ok ()
  | .contract => .error .contextInvalidAction
  | _ => .error .contextInternal

inductive Signer where
  | node (address signature : RuntimeVal) (children : List Signer)
  deriving Repr

def Signer.address : Signer → RuntimeVal
  | .node address _ _ => address

def Signer.signature : Signer → RuntimeVal
  | .node _ signature _ => signature

def Signer.children : Signer → List Signer
  | .node _ _ children => children

/-- Credential siblings arrive in strictly increasing address order. -/
private def strictlyOrdered : List Signer → Bool
  | [] | [_] => true
  | before :: current :: rest =>
    ValueOrder.compareValues before.address current.address == .lt &&
      strictlyOrdered (current :: rest)

private def validAddress : RuntimeVal → Bool
  | .address _ | .contractAddress _ | .muxedAccount .. | .muxedContract .. => true
  | _ => false

private def validSigners (signers : List Signer) : Bool :=
  strictlyOrdered signers &&
    (signers.attach.all fun signer =>
      validAddress signer.val.address && validSigners signer.val.children)
termination_by sizeOf signers
decreasing_by
  have member := List.sizeOf_lt_of_mem signer.property
  cases value : signer.val with
  | node address signature children =>
    rw [value] at member
    simp [Signer.children]
    simp at member
    omega

structure Tracker where
  signers : List Signer
  path : Auth.Path := []
  exhausted : List Auth.Path := []
  deriving Repr

def Tracker.ofSigners (signers : List Signer) : Except Error Tracker :=
  if validSigners signers then .ok { signers } else .error .authInvalidInput

/-- Traverse from the synthetic root, returning the children of the current signer. -/
def childrenAt (signers : List Signer) : Auth.Path → Option (List Signer)
  | [] => some signers
  | index :: rest => signers[index]?.bind fun signer => childrenAt signer.children rest

def Tracker.currentSigners (tracker : Tracker) : Except Error (List Signer) :=
  match childrenAt tracker.signers tracker.path with
  | some signers => .ok signers
  | none => .error .authInternal

def Tracker.getSigners (tracker : Tracker) : Except Error (List RuntimeVal) :=
  tracker.currentSigners.map (List.map Signer.address)

/-- Match the first child by decoded address equality. Inspect exhaustion only
    after the address match, as in the native tracker. -/
def Tracker.enter (tracker : Tracker) (address : RuntimeVal) :
    Except Error (RuntimeVal × Tracker) := do
  let signers ← tracker.currentSigners
  let some (index, signer) := signers.zipIdx.findSome? fun (signer, index) =>
      if signer.address = address then some (index, signer) else none
    | throw .authInvalidInput
  let path := tracker.path ++ [index]
  if path ∈ tracker.exhausted then throw .authInvalidInput
  return (signer.signature, { tracker with path, exhausted := path :: tracker.exhausted })

def Tracker.finishDelegation (tracker : Tracker) : Tracker :=
  { tracker with path := tracker.path.dropLast }

structure Frame where
  payload : RuntimeVal
  context : RuntimeVal
  tracker : Option Tracker := none
  deriving Repr

inductive Target where
  | classicAccount (id : BitVec 256)
  | customAccount (id : BitVec 256)
  deriving DecidableEq, Repr

structure Check where
  target : Target
  payload : RuntimeVal
  signature : RuntimeVal
  context : RuntimeVal
  deriving Repr

def Check.arguments (check : Check) : List RuntimeVal :=
  [check.payload, check.signature, check.context]

private def activeFrame (context : Context) (frame : Option Frame) : Except Error Frame := do
  context.requireCheckAuth
  match frame with
  | some frame => .ok frame
  | none => .error .authInternal

def getSigners (context : Context) (frame : Option Frame) : Except Error (List RuntimeVal) := do
  let frame ← activeFrame context frame
  match frame.tracker with
  | none => return []
  | some tracker => tracker.getSigners

/-- The custom-account branch runs the delegated contract's `__check_auth`
    via an internal call with reentry prohibited. Classic accounts use the
    payload and signature directly. The same authentication frame supplies the
    payload and context throughout the delegation. -/
def enterDelegation (context : Context) (frame : Option Frame) (address : RuntimeVal) :
    Except Error (Check × Frame) := do
  let frame ← activeFrame context frame
  let some tracker := frame.tracker | throw .authInvalidInput
  let (signature, tracker) ← tracker.enter address
  let target ← match address with
    | .address id => .ok (.classicAccount id)
    | .contractAddress id => .ok (.customAccount id)
    | _ => .error .objectInternal
  return (⟨target, frame.payload, signature, frame.context⟩, { frame with tracker := some tracker })

def Frame.finishDelegation (frame : Frame) : Except Error Frame :=
  match frame.tracker with
  | none => .error .authInternal
  | some tracker => .ok { frame with tracker := some tracker.finishDelegation }

/-- Auth-only state at a call savepoint. New authentication scopes occupy the
    head; delegated checks use the current scope without pushing another one.
    Use a savepoint that includes the account tracker. Native nested calls
    omit borrowed account trackers, including the tracker being authenticated. -/
abbrev Stack := List Frame

def withSavepoint (stack : Stack) (run : Stack → Except ε (α × Stack)) :
    Except ε α × Stack :=
  match run stack with
  | .ok (result, next) => (.ok result, next)
  | .error error => (.error error, stack)

theorem withSavepoint_rollback {stack : Stack} {run : Stack → Except ε (α × Stack)}
    {error : ε} (failed : run stack = .error error) :
    withSavepoint stack run = (.error error, stack) := by
  simp [withSavepoint, failed]

theorem withSavepoint_commit {stack next : Stack} {run : Stack → Except ε (α × Stack)}
    {result : α} (success : run stack = .ok (result, next)) :
    withSavepoint stack run = (.ok result, next) := by
  simp [withSavepoint, success]

theorem getSigners_without_tracker (payload context : RuntimeVal) :
    getSigners .checkAuth (some { payload, context }) = .ok [] := rfl

theorem getSigners_non_auth_contract (frame : Option Frame) :
    getSigners .contract frame = .error .contextInvalidAction := rfl

theorem enterDelegation_non_auth_contract (frame : Option Frame) (address : RuntimeVal) :
    enterDelegation .contract frame address = .error .contextInvalidAction := rfl

theorem getSigners_includes_exhausted {tracker : Tracker} {signers : List Signer}
    (current : childrenAt tracker.signers tracker.path = some signers) :
    tracker.getSigners = .ok (signers.map Signer.address) := by
  simp [Tracker.getSigners, Tracker.currentSigners, current, Except.map]

theorem enter_uses_current_signer {tracker next : Tracker} {address signature : RuntimeVal}
    (success : tracker.enter address = .ok (signature, next)) :
    ∃ (children : List Signer) (signer : Signer) (index : Nat),
      childrenAt tracker.signers tracker.path = some children ∧
      children[index]? = some signer ∧
      signer.address = address ∧ signer.signature = signature ∧
      tracker.path ++ [index] ∉ tracker.exhausted ∧
      next.signers = tracker.signers ∧
      next.path = tracker.path ++ [index] ∧
      next.exhausted = next.path :: tracker.exhausted := by
  unfold Tracker.enter Tracker.currentSigners at success
  cases current : childrenAt tracker.signers tracker.path with
  | none => simp [current, Bind.bind, Except.bind] at success
  | some children =>
    simp only [current, Bind.bind, Except.bind] at success
    split at success
    next index signer found =>
      split at success
      · contradiction
      next fresh =>
        obtain ⟨pair, indexed, candidate⟩ := List.exists_of_findSome?_eq_some found
        rcases pair with ⟨other, offset⟩
        simp only at candidate
        split at candidate
        next addressEq =>
          cases candidate
          cases success
          exact ⟨children, signer, index, rfl,
            List.mk_mem_zipIdx_iff_getElem?.mp indexed, addressEq, rfl, fresh, rfl, rfl, rfl⟩
        · contradiction
    next missing => contradiction

theorem childrenAt_append (signers : List Signer) (path extension : Auth.Path) :
    childrenAt signers (path ++ extension) =
      (childrenAt signers path).bind (childrenAt · extension) := by
  induction path generalizing signers with
  | nil => rfl
  | cons index path ih =>
    simp only [List.cons_append, childrenAt]
    cases signers[index]? with
    | none => rfl
    | some signer => exact ih signer.children

theorem enter_getSigners_nested {tracker next : Tracker} {address signature : RuntimeVal}
    (success : tracker.enter address = .ok (signature, next)) :
    ∃ (children : List Signer) (signer : Signer) (index : Nat),
      childrenAt tracker.signers tracker.path = some children ∧
      children[index]? = some signer ∧ signer.address = address ∧ signer.signature = signature ∧
      next.getSigners = .ok (signer.children.map Signer.address) := by
  obtain ⟨children, signer, index, current, selected, addr, sig, _, signers, path, _⟩ :=
    enter_uses_current_signer success
  refine ⟨children, signer, index, current, selected, addr, sig, ?_⟩
  apply getSigners_includes_exhausted
  simp [signers, path, childrenAt_append, current, childrenAt, selected]

theorem enter_consumes_one {tracker next : Tracker} {address signature : RuntimeVal}
    (success : tracker.enter address = .ok (signature, next)) :
    ∃ index : Nat,
      next.path = tracker.path ++ [index] ∧
      next.finishDelegation =
        { tracker with exhausted := (tracker.path ++ [index]) :: tracker.exhausted } := by
  obtain ⟨_, _, index, _, _, _, _, _, signers, path, exhausted⟩ :=
    enter_uses_current_signer success
  refine ⟨index, path, ?_⟩
  cases tracker
  cases next
  simp_all [Tracker.finishDelegation]

theorem consumed_signer_cannot_be_reused {tracker next : Tracker} {address signature : RuntimeVal}
    (success : tracker.enter address = .ok (signature, next)) :
    next.finishDelegation.enter address = .error .authInvalidInput := by
  obtain ⟨_, _, index, _, _, _, _, _, signers, path, exhausted⟩ :=
    enter_uses_current_signer success
  have current : next.finishDelegation.currentSigners = tracker.currentSigners := by
    simp [Tracker.currentSigners, Tracker.finishDelegation, signers, path]
  unfold Tracker.enter at success ⊢
  rw [current]
  cases located : tracker.currentSigners with
  | error error => simp [located, Bind.bind, Except.bind] at success
  | ok children =>
    simp only [located, Bind.bind, Except.bind] at success ⊢
    split at success
    next matched signer found =>
      split at success
      · contradiction
      · have same : next.path = tracker.path ++ [matched] := by
          cases success
          rfl
        simp [Tracker.finishDelegation, exhausted, same, throw, throwThe]
        rfl
    next missing => contradiction

theorem enterDelegation_preserves_auth_context
    {context : Context} {frame next : Frame} {address : RuntimeVal} {check : Check}
    (success : enterDelegation context (some frame) address = .ok (check, next)) :
    check.payload = frame.payload ∧ check.context = frame.context ∧
      next.payload = frame.payload ∧ next.context = frame.context := by
  unfold enterDelegation at success
  cases context <;>
    simp [activeFrame, Context.requireCheckAuth, Bind.bind, Except.bind, throw, throwThe, Pure.pure, Except.pure] at success
  split at success
  next tracker supplied =>
    split at success
    · contradiction
    · cases address <;> simp_all <;> obtain ⟨rfl, rfl⟩ := success <;> simp
  next missing => contradiction

end SorobanLean.Host.DelegatedAccountAuth
