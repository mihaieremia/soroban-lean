import NativeU256
import NativeBudget.RefCellEffects
import NativeU256Host.Reviewed
import SorobanLean.Host.GuestInt256
import SorobanLean.Host.ImportDispatch
import SorobanLean.ProofAudit

namespace NativeU256Host

open Aeneas Aeneas.Std
open SorobanLean.Host
open SorobanLean.Wasm (Trap)
open NativeBudget.RefCellEffects (Cell)
open NativeBudget.Code.stellar_xdr.generated.contract_cost_type (ContractCostType)

abbrev Word := BitVec 64
abbrev Table := GuestObjects.Table

inductive Piece where
  | highHigh | highLow | lowHigh | lowLow
  deriving DecidableEq, Repr

def Piece.get : Piece → Math.Word → UInt64
  | .highHigh => Int256Codec.obj_to_u256_hi_hi
  | .highLow => Int256Codec.obj_to_u256_hi_lo
  | .lowHigh => Int256Codec.obj_to_u256_lo_hi
  | .lowLow => Int256Codec.obj_to_u256_lo_lo

inductive Event where
  | charge (kind : Budget.CostType) (input : Option UInt64)
  | validateObject
  | read (part : Piece)
  | allocate (index : Nat)
  deriving DecidableEq, Repr

structure State where
  budget : Cell
  objects : Table
  events : List Event := []

abbrev Action := ImportDispatch.Action State

private def hostResult : core.result.Result Unit NativeBudget.Code.host.error.HostError → Except Trap Unit
  | .Ok () => .ok ()
  | .Err error => .error (.hostError ⟨error.error.1.bv⟩ ⟨error.error.2.bv⟩)

private def toNative : UInt64 → U64 := fun x => ⟨x.toBitVec⟩

def charge (kind : ContractCostType) (input : Option UInt64 := none) : Action Unit := ExceptT.mk fun state =>
  let receipt := NativeBudget.RefCellEffects.run state.budget kind 1#u64 (input.map toNative)
  (hostResult receipt.result, { state with
    budget := receipt.cell, events := state.events ++ [.charge (NativeBudget.Bridge.costType kind) input] })

def addCost := NativeU256Host.Reviewed.addCost

def visitCost := NativeU256Host.Reviewed.visitCost

def allocationCost := NativeU256Host.Reviewed.allocationCost

abbrev allocationBytes : UInt64 := NativeU256Host.Reviewed.allocationBytes

private theorem action_bind {α β : Type} (action : Action α) (next : α → Action β) (state : State) :
    (action >>= next).run state = match action.run state with
      | (.ok value, nextState) => (next value).run nextState
      | (.error trap, nextState) => (.error trap, nextState) := by
  cases result : action.run state with
  | mk outcome nextState =>
    change action state = _ at result
    change (match action state with | (outcome, updated) => ExceptT.bindCont next outcome updated) = _
    rw [result]
    cases outcome <;> rfl

private theorem action_pure {α : Type} (value : α) (state : State) :
    (pure value : Action α).run state = (.ok value, state) := rfl

private theorem action_throw {α : Type} (trap : Trap) (state : State) :
    (throw trap : Action α).run state = (.error trap, state) := rfl

private theorem action_mk {α : Type} (body : State → Except Trap α × State) (state : State) :
    (ExceptT.mk body : Action α).run state = body state := rfl

private def meterTrap : Budget.MeterError → Trap
  | .internalError => .hostError 7 7
  | .exceededLimit => .hostError 7 5

/-- Each successful RefCell borrow runs the matching whole Lean meter and
preserves the cost schedule, including exact writes on budget failure. -/
theorem charge_meter (kind : ContractCostType) (input : Option UInt64) (state : State)
    (free : state.budget.borrowCount = 0) :
    let initial := state.budget.contents
    let outcome := Budget.bulkCharge (NativeBudget.Bridge.schedule initial) (NativeBudget.Bridge.meter initial)
      (NativeBudget.Bridge.costType kind) 1 input
    let (result, next) := (charge kind input).run state
    result = outcome.1.mapError meterTrap ∧
      NativeBudget.Bridge.meter next.budget.contents = outcome.2 ∧
      NativeBudget.Bridge.schedule next.budget.contents = NativeBudget.Bridge.schedule initial := by
  obtain ⟨next, charged, projected, costs⟩ := NativeBudget.Bridge.impl_charge_meter_projection
    state.budget.contents kind 1#u64 (input.map toNative)
  have iterations : NativeBudget.Bridge.toWord (1#u64) = 1 := rfl
  have converted : (input.map toNative).map NativeBudget.Bridge.toWord = input := by
    cases input <;> rfl
  simp only [iterations, converted] at charged projected
  obtain ⟨held, _, _, receiptCharge, _, written⟩ :=
    NativeBudget.RefCellEffects.charge_writes_payload_before_guard_drop state.budget kind 1#u64
      (input.map toNative) free
  have equal := Result.ok_injective (charged.symm.trans receiptCharge)
  have result := congrArg Prod.fst equal
  dsimp only at result
  have contents : next = held.contents := congrArg Prod.snd equal
  change hostResult (NativeBudget.RefCellEffects.run state.budget kind 1#u64 (input.map toNative)).result = _ ∧
    NativeBudget.Bridge.meter (NativeBudget.RefCellEffects.run state.budget kind 1#u64 (input.map toNative)).cell.contents = _ ∧
    NativeBudget.Bridge.schedule (NativeBudget.RefCellEffects.run state.budget kind 1#u64 (input.map toNative)).cell.contents = _
  refine ⟨?_, ?_, ?_⟩
  · rw [← result]
    cases (Budget.bulkCharge (NativeBudget.Bridge.schedule state.budget.contents)
      (NativeBudget.Bridge.meter state.budget.contents) (NativeBudget.Bridge.costType kind) 1 input).1 with
    | ok value => cases value; rfl
    | error error => cases error <;> rfl
  · rw [written, ← contents]
    exact projected
  · rw [written, ← contents]
    exact costs

/-- Host object words use an odd handle after VM translation. -/
def absoluteReference (index : Nat) : Word := Value.packFields (BitVec.ofNat 32 (2 * index + 1)) 0 70

def objectIndex (wire : Word) : Nat := (Value.major wire).toNat / 2

theorem absoluteReference_index (index : Nat) (capacity : index < 2^31) :
    (Value.major (absoluteReference index)).toNat % 2 = 1 ∧ objectIndex (absoluteReference index) = index := by
  unfold absoluteReference objectIndex
  rw [Value.major_packFields, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * index + 1 < 2^32)]
  omega

private def lookupAbsolute (objects : Table) (wire : Word) : Except Trap Math.Word :=
  if (Value.major wire).toNat % 2 = 0 then .error (.hostError 4 7)
  else GuestInt256.readInt256Object objects .unsigned (GuestObjects.reference (objectIndex wire) 70)

private def access (wire : Word) (event : Event) (project : Math.Word → α) : Action α := do
  charge visitCost
  ExceptT.mk fun state =>
    ((lookupAbsolute state.objects wire).map project, { state with events := state.events ++ [event] })

/-- The blanket `Env` implementation validates the U256Object before calling
its getter, and validates the constructor's returned U256Object. -/
def validateObject (wire : Word) : Action Unit := access wire .validateObject (fun _ => ())

/-- Each getter first runs the common `Env` integrity check, then makes its own
metered native visit and projects the requested word from the object. -/
def visit (wire : Word) (part : Piece) : Action UInt64 := do
  validateObject wire
  access wire (.read part) part.get

/-- The common conversion tries the tagged small value before the four getters. -/
def read (wire : Word) : Action Math.Word := do
  if Value.rawTag wire = 12 then
    pure (GuestInt256.extendSmall .unsigned 256 (Value.body wire))
  else if Value.rawTag wire = 70 then
    let hh ← visit wire .highHigh
    let hl ← visit wire .highLow
    let lh ← visit wire .lowHigh
    let ll ← visit wire .lowLow
    pure (Int256Codec.obj_from_u256_pieces hh hl lh ll)
  else throw GuestObjects.unexpectedType

/-- Small results preserve the table. An object result checks its index, charges
for one HostObject, and appends the value to the same projected table. -/
def encode (bits : Math.Word) : Action Word := do
  if bits.toNat < 2^56 then pure (Value.pack (bits.setWidth 56) 12)
  else
    let index ← ExceptT.mk fun state =>
      if state.objects.size < 2^31 then (.ok state.objects.size, state)
      else (.error .resourceLimit, state)
    charge allocationCost (some allocationBytes)
    let wire ← ExceptT.mk fun state =>
      (.ok (absoluteReference index), { state with
        objects := state.objects.push (.int256 .unsigned bits), events := state.events ++ [.allocate index] })
    validateObject wire
    pure wire

inductive Variant where
  | trapping | nullable
  deriving DecidableEq, Repr

def finish (variant : Variant) (result : Option Math.Word) : Action Word :=
  match result with
  | some value => encode value
  | none => match variant with
    | .trapping => throw (.hostError 4 0)
    | .nullable => pure Value.fromVoid

/-- The pinned host functions charge before either decode and apply checked
addition before the selected error or result conversion. -/
def add (variant : Variant) (lhs rhs : Word) : Action Word := do
  charge addCost
  let x ← read lhs
  let y ← read rhs
  finish variant (Math.u256_checked_add x y)

/-- This is the source order, with each attempted charge's resulting state
retained even when the call exits before arithmetic or encoding. -/
theorem add_order (variant : Variant) (lhs rhs : Word) (state : State) :
    (add variant lhs rhs).run state =
      match (charge addCost).run state with
      | (.ok _, first) => match (read lhs).run first with
        | (.ok left, second) => match (read rhs).run second with
          | (.ok right, third) => (finish variant (Math.u256_checked_add left right)).run third
          | (.error error, next) => (.error error, next)
        | (.error error, next) => (.error error, next)
      | (.error error, next) => (.error error, next) := by
  simp only [add, action_bind]
  cases (charge addCost).run state with
  | mk outcome first => cases outcome with
    | error error => rfl
    | ok _ =>
      dsimp only
      cases (read lhs).run first with
      | mk outcome second => cases outcome with
        | error error => rfl
        | ok _ =>
          dsimp only
          cases (read rhs).run second with
          | mk outcome third => cases outcome <;> rfl

theorem read_small (body : BitVec 56) (state : State) :
    (read (Value.pack body 12)).run state = (.ok (GuestInt256.extendSmall .unsigned 256 body), state) := by
  simp [read, Value.rawTag_pack, Value.body_pack, action_pure]

private theorem charged_objects (kind : ContractCostType) (input : Option UInt64) (state : State) :
    ((charge kind input).run state).2.objects = state.objects := rfl

private theorem access_available (wire : Word) (event : Event) (project : Math.Word → α)
    (state next : State) (bits : Math.Word)
    (charged : (charge visitCost).run state = (.ok (), next))
    (absolute : (Value.major wire).toNat % 2 = 1)
    (found : GuestInt256.readInt256Object state.objects .unsigned (GuestObjects.reference (objectIndex wire) 70) = .ok bits) :
    (access wire event project).run state = (.ok (project bits), { next with events := next.events ++ [event] }) := by
  have unchanged : next.objects = state.objects := by
    have retained := charged_objects visitCost none state
    rw [charged] at retained
    exact retained
  unfold access
  rw [action_bind, charged]
  change ((lookupAbsolute next.objects wire).map project, _) = _
  rw [lookupAbsolute, unchanged, ite_eq_right (by omega), found]
  rfl

theorem object_validation (wire : Word) (state next : State) (bits : Math.Word)
    (charged : (charge visitCost).run state = (.ok (), next))
    (absolute : (Value.major wire).toNat % 2 = 1)
    (found : GuestInt256.readInt256Object state.objects .unsigned (GuestObjects.reference (objectIndex wire) 70) = .ok bits) :
    (validateObject wire).run state = (.ok (), { next with events := next.events ++ [.validateObject] }) :=
  access_available wire .validateObject (fun _ => ()) state next bits charged absolute found

theorem reassemble (bits : Math.Word) : Int256Codec.obj_from_u256_pieces
    (Piece.get .highHigh bits) (Piece.get .highLow bits) (Piece.get .lowHigh bits) (Piece.get .lowLow bits) = bits := by
  apply BitVec.eq_of_toNat_eq
  rw [Int256Codec.obj_from_u256_pieces_spec]
  simp only [Piece.get, Int256Codec.obj_to_u256_hi_hi_spec, Int256Codec.obj_to_u256_hi_lo_spec,
    Int256Codec.obj_to_u256_lo_hi_spec, Int256Codec.obj_to_u256_lo_lo_spec]
  have width := bits.isLt
  omega

/-- The object branch invokes each charged getter in source order before
reassembling the resulting four words. -/
theorem read_object_order (wire : Word) (state : State) (object : Value.rawTag wire = 70) :
    (read wire).run state =
      match (visit wire .highHigh).run state with
      | (.ok hh, first) => match (visit wire .highLow).run first with
        | (.ok hl, second) => match (visit wire .lowHigh).run second with
          | (.ok lh, third) => match (visit wire .lowLow).run third with
            | (.ok ll, fourth) => (.ok (Int256Codec.obj_from_u256_pieces hh hl lh ll), fourth)
            | (.error error, next) => (.error error, next)
          | (.error error, next) => (.error error, next)
        | (.error error, next) => (.error error, next)
      | (.error error, next) => (.error error, next) := by
  unfold read
  rw [object]
  simp only [show (70 : BitVec 8) ≠ 12 by decide, ite_false, ite_true, action_bind, action_pure]
  cases (visit wire .highHigh).run state with
  | mk outcome first => cases outcome with
    | error error => rfl
    | ok _ =>
      dsimp only
      cases (visit wire .highLow).run first with
      | mk outcome second => cases outcome with
        | error error => rfl
        | ok _ =>
          dsimp only
          cases (visit wire .lowHigh).run second with
          | mk outcome third => cases outcome with
            | error error => rfl
            | ok _ =>
              dsimp only
              cases (visit wire .lowLow).run third with
              | mk outcome fourth => cases outcome <;> rfl

theorem read_object_piece (wire : Word) (part : Piece) (state checked next : State) (bits : Math.Word)
    (valid : (validateObject wire).run state = (.ok (), checked))
    (charged : (charge visitCost).run checked = (.ok (), next))
    (absolute : (Value.major wire).toNat % 2 = 1)
    (found : GuestInt256.readInt256Object checked.objects .unsigned (GuestObjects.reference (objectIndex wire) 70) = .ok bits) :
    (visit wire part).run state = (.ok (part.get bits), { next with events := next.events ++ [.read part] }) := by
  rw [visit, action_bind, valid]
  exact access_available wire (.read part) part.get checked next bits charged absolute found

theorem encode_small (bits : Math.Word) (state : State) (fits : bits.toNat < 2^56) :
    (encode bits).run state =
      ((GuestInt256.encodeInt256 state.objects .unsigned bits).map Prod.fst, state) := by
  rw [GuestInt256.encode_uint256_spec, ite_eq_left fits, encode, ite_eq_left fits, action_pure]
  rfl

/-- The post-conversion integrity check returns after the object append. A
limit error in that check therefore carries the already-allocated object. -/
theorem encode_object (bits : Math.Word) (state next : State) (large : ¬ bits.toNat < 2^56)
    (capacity : state.objects.size < 2^31)
    (charged : (charge allocationCost (some allocationBytes)).run state = (.ok (), next)) :
    let index := state.objects.size
    let wire := absoluteReference index
    let allocated := { next with
      objects := state.objects.push (.int256 .unsigned bits), events := next.events ++ [.allocate index] }
    (encode bits).run state =
      let (result, final) := (validateObject wire).run allocated
      (result.map (fun _ => wire), final) := by
  have unchanged : next.objects = state.objects := by
    have retained := charged_objects allocationCost (some allocationBytes) state
    rw [charged] at retained
    exact retained
  simp only [encode, ite_eq_right large, action_bind, action_mk, ite_eq_left capacity, charged,
    unchanged]
  cases (validateObject (absoluteReference state.objects.size)).run
    { next with
      objects := state.objects.push (.int256 .unsigned bits)
      events := next.events ++ [.allocate state.objects.size] } with
  | mk outcome final => cases outcome <;> rfl

theorem trapping_rejects (state : State) :
    (finish .trapping none).run state = (.error (.hostError 4 0), state) := rfl

theorem nullable_returns_void (state : State) :
    (finish .nullable none).run state = (.ok Value.fromVoid, state) := rfl

/-- The arithmetic input is the same native U256 value already proved by the
kernel checker. Both Host variants consume this single checked outcome. -/
theorem kernel_result (lhs rhs : NativeU256.Code.ethnum.uint.U256) :
    NativeU256.Bridge.observe (NativeU256.Code.host.num.soroban_checked_add lhs rhs) =
      Result.ok ((Math.u256_checked_add (NativeU256.Bridge.word lhs) (NativeU256.Bridge.word rhs)).map BitVec.toNat) :=
  NativeU256.Bridge.checked_add_model lhs rhs

/-- With the three pre-arithmetic steps observed, the two host variants
consume the same verified native sum and diverge only at conversion. -/
theorem add_consumes_checked_kernel (variant : Variant) (wireL wireR : Word)
    (lhs rhs : NativeU256.Code.ethnum.uint.U256) (before metered leftRead rightRead : State)
    (charged : (charge addCost).run before = (.ok (), metered))
    (decodedL : (read wireL).run metered = (.ok (NativeU256.Bridge.word lhs), leftRead))
    (decodedR : (read wireR).run leftRead = (.ok (NativeU256.Bridge.word rhs), rightRead)) :
    let outcome := Math.u256_checked_add (NativeU256.Bridge.word lhs) (NativeU256.Bridge.word rhs)
    NativeU256.Bridge.observe (NativeU256.Code.host.num.soroban_checked_add lhs rhs) =
      .ok (outcome.map BitVec.toNat) ∧
      (add variant wireL wireR).run before = (finish variant outcome).run rightRead := by
  refine ⟨kernel_result lhs rhs, ?_⟩
  rw [add_order, charged]
  simp only [decodedL, decodedR]

/-- The four successful object getter receipts recover their common payload. -/
theorem object_pieces_recover_value (wire : Word) (bits : Math.Word)
    (before first second third fourth : State) (tag : Value.rawTag wire = 70)
    (hh : (visit wire .highHigh).run before = (.ok (Piece.get .highHigh bits), first))
    (hl : (visit wire .highLow).run first = (.ok (Piece.get .highLow bits), second))
    (lh : (visit wire .lowHigh).run second = (.ok (Piece.get .lowHigh bits), third))
    (ll : (visit wire .lowLow).run third = (.ok (Piece.get .lowLow bits), fourth)) :
    (read wire).run before = (.ok bits, fourth) := by
  rw [read_object_order wire before tag, hh]
  simp only [hl, lh, ll, reassemble]

end NativeU256Host

#audit_soroban_theorem NativeU256Host.charge_meter
#audit_soroban_theorem NativeU256Host.absoluteReference_index
#audit_soroban_theorem NativeU256Host.add_order
#audit_soroban_theorem NativeU256Host.read_small
#audit_soroban_theorem NativeU256Host.reassemble
#audit_soroban_theorem NativeU256Host.read_object_order
#audit_soroban_theorem NativeU256Host.object_validation
#audit_soroban_theorem NativeU256Host.read_object_piece
#audit_soroban_theorem NativeU256Host.encode_small
#audit_soroban_theorem NativeU256Host.encode_object
#audit_soroban_theorem NativeU256Host.trapping_rejects
#audit_soroban_theorem NativeU256Host.nullable_returns_void
#audit_soroban_theorem NativeU256Host.kernel_result
#audit_soroban_theorem NativeU256Host.add_consumes_checked_kernel
#audit_soroban_theorem NativeU256Host.object_pieces_recover_value
