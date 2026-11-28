import SorobanLean.Host.Auth
import SorobanLean.Host.RuntimeVal
import SorobanLean.Wasm.Syntax

namespace SorobanLean.Host.InvokerAuth

open SorobanLean.Wasm (Trap)

structure Tracker where
  grantor : Auth.ContractId
  invocation : Auth.Tracker RuntimeVal

def Tracker.start (grantor : Auth.ContractId) (tree : Auth.Tree RuntimeVal) : Tracker :=
  ⟨grantor, { root := tree }⟩

def Tracker.push (tracker : Tracker) (frame : Auth.Invocation RuntimeVal) : Tracker :=
  { tracker with invocation := tracker.invocation.push frame }

def Tracker.pop (tracker : Tracker) : Tracker :=
  { tracker with invocation := tracker.invocation.pop }

def Tracker.pending (tracker : Tracker) : Bool := tracker.invocation.frames.isEmpty

/-- Native frame exit drops the trailing trackers that have completed their scope. -/
def expire (trackers : List Tracker) : List Tracker :=
  ((trackers.reverse).dropWhile Tracker.pending).reverse

def Tracker.tryMatch (tracker : Tracker) (current who : Auth.ContractId)
    (args : Auth.Args RuntimeVal) : Option (Auth.Path × Tracker) :=
  if tracker.grantor = who ∧ tracker.grantor ≠ current then
    (tracker.invocation.extendMatch true args).map fun (path, next) =>
      (path, { tracker with invocation := next })
  else none

/-- Use the first matching grant from this invoker, preserving declaration order. -/
def consumeFirst (current who : Auth.ContractId) (args : Auth.Args RuntimeVal) :
    List Tracker → Option (List Tracker)
  | [] => none
  | tracker :: rest =>
    match tracker.tryMatch current who args with
    | some (_, next) => some (next :: rest)
    | none => (consumeFirst current who args rest).map (tracker :: ·)

theorem Tracker.pop_push (tracker : Tracker) (frame : Auth.Invocation RuntimeVal) :
    (tracker.push frame).pop = tracker := by
  cases tracker
  rfl

theorem expire_single_pending (grantor : Auth.ContractId) (tree : Auth.Tree RuntimeVal) :
    expire [Tracker.start grantor tree] = [] := rfl

theorem expire_append_pending (trackers pending : List Tracker)
    (allPending : ∀ tracker ∈ pending, Tracker.pending tracker) :
    expire (trackers ++ pending) = expire trackers := by
  have reversePending : ∀ tracker ∈ pending.reverse, Tracker.pending tracker := by
    simpa using allPending
  simp [expire, List.reverse_append, List.dropWhile_append_of_pos reversePending]

theorem Tracker.self_grant_cannot_match (tracker : Tracker) (args : Auth.Args RuntimeVal) :
    tracker.tryMatch tracker.grantor tracker.grantor args = none := by
  simp [Tracker.tryMatch]

theorem Tracker.match_consumes {tracker next : Tracker} {current who : Auth.ContractId}
    {args : Auth.Args RuntimeVal} {path : Auth.Path}
    (matched : tracker.tryMatch current who args = some (path, next)) :
    tracker.grantor = who ∧ tracker.grantor ≠ current ∧ next.grantor = who ∧
      path ∉ tracker.invocation.consumed ∧ path ∈ next.invocation.consumed ∧
      ∃ frame parents node,
        tracker.invocation.frames = ⟨frame, none⟩ :: parents ∧
        tracker.invocation.root.lookup path = some node ∧
        node.invocation = frame.withArgs args := by
  unfold Tracker.tryMatch at matched
  split at matched
  · rename_i eligible
    obtain ⟨⟨found, updated⟩, matchedInvocation, equal⟩ := Option.map_eq_some_iff.mp matched
    simp only [Prod.mk.injEq] at equal
    obtain ⟨rfl, rfl⟩ := equal
    obtain ⟨frame, parents, frames, selected, rfl⟩ :=
      Auth.Tracker.extendMatch_success matchedInvocation
    obtain ⟨node, located, same⟩ := selected.invocationMatches
    exact ⟨eligible.1, eligible.2, eligible.1, selected.fresh, List.mem_cons_self,
      frame, parents, node, frames, located, same⟩
  · contradiction

theorem consumeFirst_success {current who : Auth.ContractId} {args : Auth.Args RuntimeVal}
    {trackers next : List Tracker} (success : consumeFirst current who args trackers = some next) :
    ∃ before selected after path consumed,
      trackers = before ++ selected :: after ∧
      next = before ++ consumed :: after ∧
      selected.tryMatch current who args = some (path, consumed) ∧
      ∀ skipped ∈ before, skipped.tryMatch current who args = none := by
  induction trackers generalizing next with
  | nil => simp [consumeFirst] at success
  | cons tracker rest ih =>
    cases attempted : tracker.tryMatch current who args with
    | none =>
      simp only [consumeFirst, attempted, Option.map_eq_some_iff] at success
      obtain ⟨tail, tailSuccess, rfl⟩ := success
      obtain ⟨before, selected, after, path, consumed, old, new, matched, skipped⟩ := ih tailSuccess
      refine ⟨tracker :: before, selected, after, path, consumed, by simp [old], by simp [new],
        matched, ?_⟩
      intro entry member
      rcases List.mem_cons.mp member with rfl | member
      · exact attempted
      · exact skipped entry member
    | some result =>
      obtain ⟨path, consumed⟩ := result
      simp only [consumeFirst, attempted, Option.some.injEq] at success
      subst next
      exact ⟨[], tracker, rest, path, consumed, rfl, rfl, attempted, by simp⟩

private def unexpectedType : Trap := .hostError 8 8
private def badSize : Trap := .hostError 4 9
private def badKey : Trap := .hostError 4 2
private def badIndex : Trap := .hostError 4 1

private def readFields (value : RuntimeVal) (keys : List String) :
    Except Trap (List RuntimeVal) := do
  let .map entries := value | throw unexpectedType
  unless entries.length = keys.length do throw badSize
  (keys.zip entries).mapM fun (expected, key, field) => do
    let .symbol actual := key | throw unexpectedType
    unless actual = expected.toUTF8 do throw badKey
    return field

private def asVector : RuntimeVal → Except Trap (List RuntimeVal)
  | .vector values => .ok values
  | _ => .error unexpectedType

private def decodeEntry : Nat → RuntimeVal → Except Trap (Option (Auth.Tree RuntimeVal))
  | 0, _ => .error (.hostError 2 5)
  | depth + 1, entry => do
    let fields ← asVector entry
    let some discriminant := fields[0]? | throw badIndex
    let .symbol name := discriminant | throw unexpectedType
    if name = "Contract".toUTF8 then
      let some payload := fields[1]? | throw badIndex
      let [context, subInvocations] ← readFields payload ["context", "sub_invocations"]
        | throw badSize
      let [argVector, address, fnName] ← readFields context ["args", "contract", "fn_name"]
        | throw badSize
      let args ← asVector argVector
      let contract ← match address with
        | .contractAddress id => pure (some id)
        | .address _ => pure none
        | _ => throw unexpectedType
      let .symbol functionBytes := fnName | throw unexpectedType
      let some function := String.fromUTF8? functionBytes | throw (.hostError 8 2)
      let children ← asVector subInvocations
      let decoded ← children.mapM (decodeEntry depth)
      return contract.map fun contractId => .node ⟨contractId, function, args⟩ (decoded.filterMap id)
    else if name = "CreateContractHostFn".toUTF8 || name = "CreateContractWithCtorHostFn".toUTF8 then
      unless fields[1]?.isSome do throw badIndex
      throw .unsupportedValue
    else
      throw (.hostError 8 2)

/-- Decode the guest invocation forest. Account-address nodes cannot match any
    contract frame in this model. Creation host-function frames are unsupported. -/
def decode (entries : List RuntimeVal) : Except Trap (List (Auth.Tree RuntimeVal)) :=
  (entries.mapM (decodeEntry 100)).map (·.filterMap id)

theorem decode_empty : decode [] = .ok [] := rfl

theorem decode_empty_enum : decode [.vector []] = .error badIndex := rfl

theorem decode_wrong_entry_type : decode [.void] = .error unexpectedType := rfl

theorem decode_contract_leaf (contractId : Auth.ContractId) (fnBytes : ByteArray)
    (fnName : String) (args : List RuntimeVal)
    (validName : String.fromUTF8? fnBytes = some fnName) :
    decode [.vector [.symbol "Contract".toUTF8,
      .map [(.symbol "context".toUTF8,
             .map [(.symbol "args".toUTF8, .vector args),
                   (.symbol "contract".toUTF8, .contractAddress contractId),
                   (.symbol "fn_name".toUTF8, .symbol fnBytes)]),
            (.symbol "sub_invocations".toUTF8, .vector [])]]] =
      .ok [.node ⟨contractId, fnName, args⟩ []] := by
  simp [decode, decodeEntry, asVector, readFields, validName, Bind.bind, Except.bind,
    Pure.pure, Except.pure, Except.map, List.mapM, List.mapM.loop] <;> rfl

end SorobanLean.Host.InvokerAuth
