import NativeU256Host
import NativeU256Abi.Reviewed
import SorobanLean.Host.ValueIntegrity

namespace NativeU256Abi

open SorobanLean.Host
open SorobanLean.Wasm (Trap)
open NativeU256Host (Variant Word)

structure State where
  host : NativeU256Host.State
  /-- The current context has a borrowable ContractVM frame. -/
  relative : Option (Array Word)

abbrev Action := ImportDispatch.Action State

private def invalidInput : Trap := .hostError 8 2
private def contextError : Trap := .hostError 2 7
private def arithOverflow : Trap := .hostError 8 0

private theorem run_bind {α β : Type} (action : Action α) (next : α → Action β) (state : State) :
    (action >>= next).run state = match action.run state with
      | (.ok value, updated) => (next value).run updated
      | (.error trap, updated) => (.error trap, updated) := by
  cases result : action.run state with
  | mk outcome updated =>
    change action state = _ at result
    change (match action state with | (outcome, updated) => ExceptT.bindCont next outcome updated) = _
    rw [result]
    cases outcome <;> rfl

private theorem run_mk {α : Type} (body : State → Except Trap α × State) (state : State) :
    (ExceptT.mk body : Action α).run state = body state := rfl

private theorem run_pure {α : Type} (value : α) (state : State) :
    (pure value : Action α).run state = (.ok value, state) := rfl

private def liftHost {α : Type} (action : NativeU256Host.Action α) : Action α :=
  ExceptT.mk fun state =>
    let (result, next) := action.run state.host
    (result, { state with host := next })

def isRelative (wire : Word) : Prop := (Value.major wire).toNat % 2 = 0
instance (wire : Word) : Decidable (isRelative wire) := inferInstanceAs (Decidable (_ = 0))

/-- The raw encoder uses a wrapping U32 left shift after converting the length to U32. -/
def relativeReference (index : Nat) (tag : Value.Tag) : Word :=
  Value.packFields (BitVec.ofNat 32 (2 * index)) 0 tag

/-- Structural checks precede relative conversion for a guest-supplied U256Val. -/
def decodeU256 (wire : Word) : Except Trap Word :=
  if ValueIntegrity.isGood wire && (Value.rawTag wire == 12 || Value.rawTag wire == 70) then
    .ok wire
  else .error invalidInput

/-- Only the current frame can supply an object reference for an even guest handle. -/
def relativeToAbsolute (relative : Option (Array Word)) (wire : Word) : Except Trap Word :=
  if (Value.rawTag wire).isObject then
    if isRelative wire then
      match relative with
      | none => .error contextError
      | some table =>
        match table[(Value.major wire).toNat / 2]? with
        | some absolute =>
          if Value.rawTag absolute = Value.rawTag wire then .ok absolute
          else .error invalidInput
        | none => .error invalidInput
    else .error invalidInput
  else .ok wire

/-- Structural and referent checks performed by the outer dispatcher. -/
def checkIntegrity (wire : Word) : Action Unit := do
  if !ValueIntegrity.isGood wire then throw invalidInput
  if (Value.rawTag wire).isObject then
    liftHost (NativeU256Host.validateObject wire)

/-- This charge is for an Object wrapper in a frame, separate from HostObject allocation. -/
abbrev relativeAllocationBytes : UInt64 := Reviewed.relativeAllocationBytes

/-- Constructor errors see the table after the append and the budget after the charge. -/
def publishObject (wire : Word) : Action Word := do
  liftHost (NativeU256Host.charge NativeU256Host.allocationCost (some relativeAllocationBytes))
  ExceptT.mk fun state =>
    match state.relative with
    | none => (.error contextError, state)
    | some table =>
      let updated := { state with relative := some (table.push wire) }
      if table.size < 2^32 then
        (.ok (relativeReference table.size (Value.rawTag wire)), updated)
      else (.error arithOverflow, updated)

def absoluteToRelative (wire : Word) : Action Word :=
  if (Value.rawTag wire).isObject then
    if isRelative wire then throw contextError else publishObject wire
  else pure wire

def operand (wire : Word) : Action Word := do
  let absolute ← ExceptT.mk fun state =>
    ((decodeU256 wire).bind (relativeToAbsolute state.relative), state)
  checkIntegrity absolute
  pure absolute

def returnValue (wire : Word) : Action Word := do
  checkIntegrity wire
  absoluteToRelative wire

/-- Composition begins after dispatch overhead. Wasmi I64 payloads retain all 64 bits. -/
def addBody (variant : Variant) (lhs rhs : Word) : Action Word := do
  let left ← operand lhs
  let right ← operand rhs
  let result ← liftHost (NativeU256Host.add variant left right)
  returnValue result

theorem decode_small (body : BitVec 56) : decodeU256 (Value.pack body 12) = .ok (Value.pack body 12) := by
  simp [decodeU256, ValueIntegrity.isGood]

theorem decode_object (major : BitVec 32) (minor : BitVec 24) :
    decodeU256 (Value.packFields major minor 70) =
      if minor = 0 then .ok (Value.packFields major minor 70) else .error invalidInput := by
  have tag : (Value.rawTag (Value.packFields major minor 70)).isObject = true := by simp; decide
  rw [decodeU256, ValueIntegrity.object_validity _ tag]
  by_cases h : minor = 0 <;> simp [h]

theorem reference_fields (index : Nat) (tag : Value.Tag) (fits : index < 2^31) :
    isRelative (relativeReference index tag) ∧
    (Value.major (relativeReference index tag)).toNat / 2 = index := by
  unfold isRelative relativeReference
  rw [Value.major_packFields, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * index < 2^32)]
  omega

theorem absolute_guest_rejected (table : Option (Array Word)) (wire : Word)
    (tag : (Value.rawTag wire).isObject = true) (absolute : ¬ isRelative wire) :
    relativeToAbsolute table wire = .error invalidInput := by
  simp [relativeToAbsolute, tag, absolute]

theorem missing_guest_index (table : Array Word) (index : Nat) (tag : Value.Tag)
    (object : tag.isObject = true) (fits : index < 2^31) (missing : table[index]? = none) :
    relativeToAbsolute (some table) (relativeReference index tag) = .error invalidInput := by
  obtain ⟨even, decoded⟩ := reference_fields index tag fits
  have tagged : (Value.rawTag (relativeReference index tag)).isObject = true := by
    simpa [relativeReference]
  simp only [relativeToAbsolute, tagged, ite_eq_left even, decoded, missing, ↓reduceIte]

theorem guest_index_uses_current_slot (table : Array Word) (index : Nat) (tag : Value.Tag)
    (object : tag.isObject = true) (fits : index < 2^31) (absolute : Word)
    (slot : table[index]? = some absolute) :
    relativeToAbsolute (some table) (relativeReference index tag) =
      if Value.rawTag absolute = tag then .ok absolute else .error invalidInput := by
  obtain ⟨even, decoded⟩ := reference_fields index tag fits
  have tagged : (Value.rawTag (relativeReference index tag)).isObject = true := by
    simpa [relativeReference]
  simp only [relativeToAbsolute, tagged, ite_eq_left even, decoded, slot]
  simp [relativeReference]

theorem small_operand (body : BitVec 56) (state : State) :
    (operand (Value.pack body 12)).run state = (.ok (Value.pack body 12), state) := by
  simp only [operand, run_bind, run_mk, decode_small, Except.bind]
  simp [relativeToAbsolute, Value.Tag.isObject, checkIntegrity, ValueIntegrity.isGood]
  rfl

theorem object_operand (wire absolute : Word) (state : State)
    (decoded : decodeU256 wire = .ok wire)
    (resolved : relativeToAbsolute state.relative wire = .ok absolute)
    (good : ValueIntegrity.isGood absolute = true)
    (tag : (Value.rawTag absolute).isObject = true) :
    (operand wire).run state =
      let (result, host) := (NativeU256Host.validateObject absolute).run state.host
      (result.map (fun _ => absolute), { state with host }) := by
  simp only [operand, run_bind, run_mk, decoded, resolved, Except.bind]
  simp only [checkIntegrity, good, tag, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp only [liftHost, run_mk]
  cases (NativeU256Host.validateObject absolute).run state.host with
  | mk result next => cases result <;> rfl

theorem publish_order (wire : Word) (state : State) :
    (publishObject wire).run state =
      let (charge, host) := (NativeU256Host.charge NativeU256Host.allocationCost
        (some relativeAllocationBytes)).run state.host
      match charge with
      | .error trap => (.error trap, { state with host })
      | .ok () => match state.relative with
        | none => (.error contextError, { state with host })
        | some table =>
          let updated := { host, relative := some (table.push wire) }
          if table.size < 2^32 then
            (.ok (relativeReference table.size (Value.rawTag wire)), updated)
          else (.error arithOverflow, updated) := by
  simp only [publishObject, run_bind, liftHost, run_mk]
  cases (NativeU256Host.charge NativeU256Host.allocationCost (some relativeAllocationBytes)).run
    state.host with
  | mk result host => cases result <;> rfl

theorem resolve_published (table : Array Word) (absolute : Word)
    (object : (Value.rawTag absolute).isObject = true) (fits : table.size < 2^31) :
    relativeToAbsolute (some (table.push absolute))
      (relativeReference table.size (Value.rawTag absolute)) = .ok absolute := by
  rw [guest_index_uses_current_slot _ _ _ object fits absolute (by simp)]
  simp

theorem return_small (body : BitVec 56) (state : State) :
    (returnValue (Value.pack body 12)).run state = (.ok (Value.pack body 12), state) := by
  simp [returnValue, checkIntegrity, ValueIntegrity.isGood, Value.Tag.isObject,
    absoluteToRelative, run_pure]

theorem return_void (state : State) :
    (returnValue Value.fromVoid).run state = (.ok Value.fromVoid, state) := by rfl

theorem add_body_order (variant : Variant) (lhs rhs : Word) (state : State) :
    (addBody variant lhs rhs).run state =
      match (operand lhs).run state with
      | (.error trap, next) => (.error trap, next)
      | (.ok left, next) => match (operand rhs).run next with
        | (.error trap, next) => (.error trap, next)
        | (.ok right, next) =>
          let (result, host) := (NativeU256Host.add variant left right).run next.host
          match result with
          | .error trap => (.error trap, { next with host })
          | .ok value => (returnValue value).run { next with host } := by
  simp only [addBody, run_bind, liftHost, run_mk]
  cases (operand lhs).run state with
  | mk left next => cases left with
    | error trap => rfl
    | ok left =>
      dsimp only
      cases (operand rhs).run next with
      | mk right next => cases right with
        | error trap => rfl
        | ok right =>
          dsimp only
          cases (NativeU256Host.add variant left right).run next.host with
          | mk result host => cases result <;> rfl

theorem relative_result_rejected (wire : Word) (state : State)
    (tag : (Value.rawTag wire).isObject = true) (relative : isRelative wire) :
    (absoluteToRelative wire).run state = (.error contextError, state) := by
  simp only [absoluteToRelative, tag, ite_eq_left relative, ↓reduceIte]
  rfl

theorem return_object (wire : Word) (state : State) (checked charged : NativeU256Host.State)
    (table : Array Word) (frame : state.relative = some table)
    (good : ValueIntegrity.isGood wire = true)
    (tag : (Value.rawTag wire).isObject = true) (absolute : ¬ isRelative wire)
    (integrity : (NativeU256Host.validateObject wire).run state.host = (.ok (), checked))
    (publication : (NativeU256Host.charge NativeU256Host.allocationCost
      (some relativeAllocationBytes)).run checked = (.ok (), charged)) :
    (returnValue wire).run state =
      (if table.size < 2^32 then .ok (relativeReference table.size (Value.rawTag wire))
        else .error arithOverflow,
        { host := charged, relative := some (table.push wire) }) := by
  simp only [returnValue, run_bind, checkIntegrity, good, tag, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, liftHost, run_mk, integrity, absoluteToRelative, ite_eq_right absolute]
  rw [publish_order]
  simp only [publication, frame]
  split <;> rfl

/-- A small result has no frame publication. The nullable variant's overflow
returns canonical Void, and the trapping variant's overflow preserves its trap. -/
theorem return_checked_overflow (variant : Variant) (state : State) :
    (do
      let result ← liftHost (NativeU256Host.finish variant none)
      returnValue result : Action Word).run state =
        (match variant with
         | .nullable => .ok Value.fromVoid
         | .trapping => .error (.hostError 4 0), state) := by
  cases variant with
  | trapping =>
    simp only [run_bind, liftHost, run_mk, NativeU256Host.trapping_rejects]
  | nullable =>
    simp only [run_bind, liftHost, run_mk, NativeU256Host.nullable_returns_void]
    exact return_void { state with host := state.host }

private theorem lift_return_order (step : NativeU256Host.Action Word) (state : State) :
    (liftHost step >>= returnValue).run state =
      let (result, host) := step.run state.host
      match result with
      | .error trap => (.error trap, { state with host })
      | .ok value => (returnValue value).run { state with host } := by
  simp only [run_bind, liftHost, run_mk]
  cases step.run state.host with
  | mk result host => cases result <;> rfl

private theorem consume_host_step (variant : Variant) (lhs rhs left right : Word)
    (before leftChecked rightChecked : State) (following : NativeU256Host.State)
    (step : NativeU256Host.Action Word)
    (leftArg : (operand lhs).run before = (.ok left, leftChecked))
    (rightArg : (operand rhs).run leftChecked = (.ok right, rightChecked))
    (invoked : (NativeU256Host.add variant left right).run rightChecked.host = step.run following) :
    (addBody variant lhs rhs).run before =
      (liftHost step >>= returnValue).run { rightChecked with host := following } := by
  rw [add_body_order, leftArg]
  simp only [rightArg]
  rw [lift_return_order, invoked]

/-- Links both dispatcher bodies to the pinned, directly proved Ethnum addition.
The exposed outcomes include every error and state update during return handling. -/
theorem add_body_consumes_native_kernel (variant : Variant) (lhs rhs left right : Word)
    (x y : NativeU256.Code.ethnum.uint.U256) (before leftChecked rightChecked : State)
    (metered leftRead rightRead : NativeU256Host.State)
    (leftArg : (operand lhs).run before = (.ok left, leftChecked))
    (rightArg : (operand rhs).run leftChecked = (.ok right, rightChecked))
    (addCharged : (NativeU256Host.charge NativeU256Host.addCost).run rightChecked.host =
      (.ok (), metered))
    (leftValue : (NativeU256Host.read left).run metered = (.ok (NativeU256.Bridge.word x), leftRead))
    (rightValue : (NativeU256Host.read right).run leftRead = (.ok (NativeU256.Bridge.word y), rightRead)) :
    let outcome := Math.u256_checked_add (NativeU256.Bridge.word x) (NativeU256.Bridge.word y)
    NativeU256.Bridge.observe (NativeU256.Code.host.num.soroban_checked_add x y) =
      .ok (outcome.map BitVec.toNat) ∧
    (addBody variant lhs rhs).run before =
      (do
        let value ← liftHost (NativeU256Host.finish variant outcome)
        returnValue value : Action Word).run { rightChecked with host := rightRead } := by
  have linked := NativeU256Host.add_consumes_checked_kernel variant left right x y
    rightChecked.host metered leftRead rightRead addCharged leftValue rightValue
  let outcome := Math.u256_checked_add (NativeU256.Bridge.word x) (NativeU256.Bridge.word y)
  exact ⟨linked.1, consume_host_step variant lhs rhs left right before leftChecked rightChecked rightRead
    (NativeU256Host.finish variant outcome) leftArg rightArg linked.2⟩

end NativeU256Abi

#audit_soroban_theorem NativeU256Abi.decode_small
#audit_soroban_theorem NativeU256Abi.decode_object
#audit_soroban_theorem NativeU256Abi.reference_fields
#audit_soroban_theorem NativeU256Abi.absolute_guest_rejected
#audit_soroban_theorem NativeU256Abi.missing_guest_index
#audit_soroban_theorem NativeU256Abi.guest_index_uses_current_slot
#audit_soroban_theorem NativeU256Abi.small_operand
#audit_soroban_theorem NativeU256Abi.object_operand
#audit_soroban_theorem NativeU256Abi.publish_order
#audit_soroban_theorem NativeU256Abi.resolve_published
#audit_soroban_theorem NativeU256Abi.return_small
#audit_soroban_theorem NativeU256Abi.return_void
#audit_soroban_theorem NativeU256Abi.add_body_order
#audit_soroban_theorem NativeU256Abi.relative_result_rejected
#audit_soroban_theorem NativeU256Abi.return_object
#audit_soroban_theorem NativeU256Abi.return_checked_overflow
#audit_soroban_theorem NativeU256Abi.add_body_consumes_native_kernel
