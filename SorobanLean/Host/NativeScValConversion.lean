import SorobanLean.Host.NativeDispatchArguments
import SorobanLean.Host.GuestInt256

namespace SorobanLean.Host.NativeScValConversion

open SorobanLean.Wasm (Trap)
open GuestObjects (Word Table Object)
open Budget (Schedule Meter bulkCharge satMul)

/-- The absolute table is shared by Host frames. List and map values retain
their typed contents here, while the returned words use native odd handles. -/
abbrev State := Table × Meter
abbrev Step (α : Type) := ExceptT Trap (StateM State) α

structure Effects where
  otherValue : Nat → RuntimeVal → Step Word
  otherKeyComparison : Word → Word → Step Ordering

def charge (schedule : Schedule) (kind : Budget.CostType) (input : UInt64) : Step Unit :=
  ExceptT.mk fun (objects, meter) =>
    let (result, reached) := bulkCharge schedule meter kind 1 (some input)
    (result.mapError NativeDispatchArguments.meterTrap, objects, reached)

def chargeCollection (schedule : Schedule) (header row : UInt64) (length : Nat) : Step Unit := do
  let bytes := satMul row (UInt64.ofNat length)
  charge schedule 2 header
  charge schedule 1 bytes
  charge schedule 2 bytes

/-- The native index-to-handle conversion is before the HostObject charge.
This source-level model assumes the frame/Host borrows succeed. -/
def allocate (schedule : Schedule) (object : Object) : Step Word :=
  ExceptT.mk fun state =>
    let index := state.1.size
    if index < 2 ^ 32 then
      match (charge schedule 1 64).run state with
      | (.error failure, reached) => (.error failure, reached)
      | (.ok (), reached) =>
        (.ok (NativeDispatchArguments.absoluteReference index object.tag), reached.1.push object, reached.2)
    else (.error (.hostError 8 0), state)

private def copyAndAllocate (schedule : Schedule) (size : UInt64) (object : Object) : Step Word := do
  charge schedule 2 size
  allocate schedule object

/-- The common scalar encoder classifies a U64/I128 as inline or an object.
In the object case the pinned Host copies the fixed-size scalar and adds it
to its global object table. -/
private def convertNumeric (schedule : Schedule) (size : UInt64) (value : RuntimeVal) : Step Word := do
  match GuestInt256.encode #[] value with
  | .error failure => throw failure
  | .ok (wire, objects) =>
    match objects[0]? with
    | none => return wire
    | some object => copyAndAllocate schedule size object

private def compareKeys (effects : Effects) (left right : Word) : Step Ordering := do
  if left = right then return .eq
  else if Value.rawTag left = SymbolCodec.smallTag ∧ Value.rawTag right = SymbolCodec.smallTag then
    match SymbolCodec.decodeSmall left, SymbolCodec.decodeSmall right with
    | .ok lhs, .ok rhs => return SymbolCodec.compareBytes lhs rhs
    | _, _ => throw (.hostError 8 2)
  else effects.otherKeyComparison left right

private def checkKeyOrder (effects : Effects) : List Word → Step Unit
  | [] | [_] => pure ()
  | left :: right :: rest => do
    unless (← compareKeys effects left right) = .lt do throw (.hostError 4 2)
    checkKeyOrder effects (right :: rest)

private def copyBytes (schedule : Schedule) (bytes : ByteArray) : Step Unit :=
  chargeCollection schedule 24 1 bytes.size

private def convertScalar (schedule : Schedule) (effects : Effects) (depth : Nat)
    (value : RuntimeVal) : Step Word :=
  match value with
  | .address id => copyAndAllocate schedule 48 (.scalar (.address id))
  | .contractAddress id => copyAndAllocate schedule 48 (.contractAddress id)
  | .muxedAccount id tag => copyAndAllocate schedule 48 (.muxedAccount id tag)
  | .u64 _ | .i64 _ | .timepoint _ | .duration _ => convertNumeric schedule 8 value
  | .int128 _ _ => convertNumeric schedule 16 value
  | .int256 _ _ => convertNumeric schedule 32 value
  | .void | .bool _ | .error _ | .u32 _ | .i32 _ =>
    convertNumeric schedule 0 value
  | .bytes bytes => do
    copyBytes schedule bytes
    allocate schedule (.bytes bytes)
  | .string bytes => do
    copyBytes schedule bytes
    allocate schedule (.string bytes)
  | .executableTag bytes => do
    copyBytes schedule bytes
    allocate schedule (.executableTag bytes)
  | .symbol bytes =>
    if bytes.size ≤ SymbolCodec.maxSmallLength then
      match SymbolCodec.encodeSmall bytes with
      | .ok word => pure word
      | .error failure => throw failure
    else do
      copyBytes schedule bytes
      match SymbolCodec.validateObject bytes with
      | .ok name => allocate schedule (.symbol name)
      | .error failure => throw failure
  | _ => effects.otherValue depth value

/- Protocol 28's supported guest values, including recursive vector and map
bodies. Protocol extensions outside this domain keep an explicit effect. -/
mutual
  def convertValue (schedule : Schedule) (effects : Effects) : Nat → RuntimeVal → Step Word
    | 0, _ => throw (.hostError 2 5)
    | depth + 1, value =>
      match value with
      | .vector values => do
        chargeCollection schedule 24 8 values.length
        let _ ← convertValues schedule effects depth values
        unless values.length < 2 ^ 32 do throw (.hostError 4 1)
        allocate schedule (.vector (values.map fun v => ⟨v, none⟩))
      | .map entries => do
        chargeCollection schedule 24 24 entries.length
        let keys ← convertEntries schedule effects depth entries
        unless entries.length < 2 ^ 32 do throw (.hostError 4 1)
        charge schedule 2 (satMul 24 (UInt64.ofNat entries.length))
        checkKeyOrder effects keys
        allocate schedule (.map (entries.map fun (k, v) => (⟨k, none⟩, ⟨v, none⟩)))
      | _ => convertScalar schedule effects depth value
  termination_by depth _ => (depth, 0)
  decreasing_by all_goals (apply Prod.Lex.left; omega)

  def convertValues (schedule : Schedule) (effects : Effects) (depth : Nat) :
      List RuntimeVal → Step (List Word)
    | [] => pure []
    | first :: rest => do
      let word ← convertValue schedule effects depth first
      return word :: (← convertValues schedule effects depth rest)
  termination_by values => (depth, values.length + 1)
  decreasing_by all_goals (apply Prod.Lex.right; simp)

  private def convertEntries (schedule : Schedule) (effects : Effects) (depth : Nat) :
      List (RuntimeVal × RuntimeVal) → Step (List Word)
    | [] => pure []
    | (key, value) :: rest => do
      let word ← convertValue schedule effects depth key
      let _ ← convertValue schedule effects depth value
      return word :: (← convertEntries schedule effects depth rest)
  termination_by entries => (depth, entries.length + 1)
  decreasing_by all_goals (apply Prod.Lex.right; simp)
end

/-- Protocol 28's `Host::scvals_to_val_vec` uses an exact-size metered
iterator with `Result<Vec<Val>, HostError>` (40 bytes) and
`Result<Val, HostError>` (24 bytes), before converting each argument.
Depth is the current Host conversion depth limit, 100 at top-level entry. -/
def convertArguments (schedule : Schedule) (effects : Effects) (depth : Nat)
    (values : List RuntimeVal) : Step (List Word) := do
  chargeCollection schedule 40 24 values.length
  convertValues schedule effects depth values

theorem allocation_charge_failure {failure : Budget.MeterError} {objects : Table}
    (valid : objects.size < 2 ^ 32)
    (failed : bulkCharge schedule start 1 1 (some 64) = (.error failure, reached)) :
    (allocate schedule object).run (objects, start) =
      (.error (NativeDispatchArguments.meterTrap failure), objects, reached) := by
  simp [allocate, charge, valid, failed, ExceptT.run, ExceptT.mk, Except.mapError]

/-- The allocated word points at the new absolute object with its precise
tag. The Host index needs to fit the 31 data bits of the handle. -/
theorem allocated_object_matches {objects : Table}
    (fits : objects.size < 2 ^ 31)
    (paid : bulkCharge schedule start 1 1 (some 64) = (.ok (), reached)) :
    ∃ word, (allocate schedule object).run (objects, start) = (.ok word, objects.push object, reached) ∧
      NativeDispatchArguments.absoluteObject (objects.push object) word = .ok object := by
  let word := NativeDispatchArguments.absoluteReference objects.size object.tag
  have capacity : objects.size < 2 ^ 32 := by omega
  have handleFits : 2 * objects.size + 1 < 2 ^ 32 := by omega
  have odd : (2 * objects.size + 1) % 2 = 1 := by omega
  have index : (2 * objects.size + 1) / 2 = objects.size := by omega
  refine ⟨word, ?_, ?_⟩
  · simp [allocate, charge, paid, ExceptT.run, ExceptT.mk, Except.mapError, capacity, word]
  · simp [word, NativeDispatchArguments.absoluteReference, NativeDispatchArguments.absoluteObject,
      NativeDispatchArguments.isRelative, NativeDispatchArguments.objectIndex, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt handleFits, odd, index]

theorem arguments_header_failure {failure : Budget.MeterError}
    (failed : bulkCharge schedule meter 2 1 (some 40) = (.error failure, reached)) :
    (convertArguments schedule effects depth args).run (objects, meter) =
      (.error (NativeDispatchArguments.meterTrap failure), objects, reached) := by
  simp [convertArguments, chargeCollection, charge, ExceptT.run, ExceptT.mk, ExceptT.bind,
    Bind.bind, StateT.bind, ExceptT.bindCont, failed, Except.mapError, StateT.pure, Pure.pure]

theorem exhausted_depth_skips_value (schedule : Schedule) (effects : Effects) (value : RuntimeVal) :
    (convertValue schedule effects 0 value).run start = (.error (.hostError 2 5), start) := by
  rw [convertValue]
  rfl

end SorobanLean.Host.NativeScValConversion
