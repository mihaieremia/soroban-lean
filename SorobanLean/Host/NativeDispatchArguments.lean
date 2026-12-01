import SorobanLean.Host.GuestObjects
import SorobanLean.Host.BudgetDispatch

namespace SorobanLean.Host.NativeDispatchArguments

open SorobanLean.Wasm (Trap)
open GuestObjects (Word)
open Budget (Schedule Meter bulkCharge satMul)

/-- Each Wasm contract frame starts with its own relative-object table.
Rows are absolute native `Val` words, in order of exposure to the guest. -/
abbrev RelativeTable := Array Word

def internalError : Trap := .hostError 2 7
def invalidValue : Trap := .hostError 8 2
def arithmeticError : Trap := .hostError 8 0

def absoluteReference (index : Nat) (tag : Value.Tag) : Word :=
  Value.packFields (BitVec.ofNat 32 (2 * index + 1)) 0 tag

def isRelative (word : Word) : Bool := (Value.major word).toNat % 2 == 0

def objectIndex (word : Word) : Nat := (Value.major word).toNat / 2

def State := RelativeTable × Meter

def Step (α : Type) := State → Except Trap α × State

def meterTrap : Budget.MeterError → Trap
  | .exceededLimit => .hostError 7 5
  | .internalError => .hostError 7 7

private def charge (schedule : Schedule) (kind : Budget.CostType) (bytes : UInt64)
    (state : State) : Except Trap Unit × State :=
  let (result, reached) := bulkCharge schedule state.2 kind 1 (some bytes)
  (result.mapError meterTrap, state.1, reached)

/-- Protocol 28's `Host::absolute_to_relative` within a live contract frame.
Pushing the entry precedes the index-to-handle conversion in the source.
The two borrow operations and diagnostic events are separate Host effects. -/
def absoluteToRelative (schedule : Schedule) (word : Word) : Step Word := fun state =>
  if !(Value.rawTag word).isObject then (.ok word, state)
  else if isRelative word then (.error internalError, state)
  else
    match charge schedule 1 8 state with
    | (.error failure, reached) => (.error failure, reached)
    | (.ok (), reached) =>
      let index := reached.1.size
      let appended := (reached.1.push word, reached.2)
      if index < 2 ^ 32 then
        (.ok (GuestObjects.reference index (Value.rawTag word)), appended)
      else
        (.error arithmeticError, appended)

/-- Protocol 28's `Host::relative_to_absolute` within a live contract frame. -/
def relativeToAbsolute (table : RelativeTable) (word : Word) : Except Trap Word :=
  if !(Value.rawTag word).isObject then .ok word
  else if !isRelative word then .error invalidValue
  else
    match table[objectIndex word]? with
    | some absolute =>
      if Value.rawTag absolute = Value.rawTag word then .ok absolute else .error invalidValue
    | none => .error invalidValue

private theorem relative_reference_fields (index : Nat) (tag : Value.Tag) (fits : index < 2 ^ 31) :
    isRelative (GuestObjects.reference index tag) = true ∧
      objectIndex (GuestObjects.reference index tag) = index := by
  have twoFits : 2 * index < 2 ^ 32 := by omega
  have even : (2 * index) % 2 = 0 := by omega
  have half : (2 * index) / 2 = index := by omega
  simp [isRelative, objectIndex, GuestObjects.reference, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt twoFits, even, half]

theorem relative_reference_reads (table : RelativeTable) (index : Nat) (word : Word)
    (fits : index < 2 ^ 31) (tagged : (Value.rawTag word).isObject = true)
    (found : table[index]? = some word) :
    relativeToAbsolute table (GuestObjects.reference index (Value.rawTag word)) = .ok word := by
  obtain ⟨relative, position⟩ := relative_reference_fields index (Value.rawTag word) fits
  simp [relativeToAbsolute, tagged, relative, position, found]

theorem absolute_word_to_relative
    (tagged : (Value.rawTag word).isObject = true) (absolute : isRelative word = false)
    (fits : table.size < 2 ^ 31)
    (paid : bulkCharge schedule meter 1 1 (some 8) = (.ok (), reached)) :
    absoluteToRelative schedule word (table, meter) =
      (.ok (GuestObjects.reference table.size (Value.rawTag word)), table.push word, reached) := by
  have capacity : table.size < 2 ^ 32 := by omega
  simp [absoluteToRelative, tagged, absolute, charge, paid, Except.mapError, capacity]
  rfl

theorem absolute_word_roundtrip
    (tagged : (Value.rawTag word).isObject = true) (absolute : isRelative word = false)
    (fits : table.size < 2 ^ 31)
    (paid : bulkCharge schedule meter 1 1 (some 8) = (.ok (), reached)) :
    ∃ relative, absoluteToRelative schedule word (table, meter) =
        (.ok relative, table.push word, reached) ∧
      relativeToAbsolute (table.push word) relative = .ok word := by
  refine ⟨_, absolute_word_to_relative tagged absolute fits paid, ?_⟩
  exact relative_reference_reads _ _ word fits tagged (by simp)

theorem failed_relative_allocation
    (tagged : (Value.rawTag word).isObject = true) (absolute : isRelative word = false)
    (failed : bulkCharge schedule meter 1 1 (some 8) = (.error .exceededLimit, reached)) :
    absoluteToRelative schedule word (table, meter) = (.error (.hostError 7 5), table, reached) := by
  simp [absoluteToRelative, tagged, absolute, charge, failed, Except.mapError, meterTrap]
  rfl

theorem rejected_relative_input_is_uncharged
    (tagged : (Value.rawTag word).isObject = true) (relative : isRelative word = true) :
    absoluteToRelative schedule word state = (.error internalError, state) := by
  simp [absoluteToRelative, tagged, relative]

def marshalArguments (schedule : Schedule) : List Word → Step (List Word)
  | [], state => (.ok [], state)
  | word :: words, state =>
    match absoluteToRelative schedule word state with
    | (.error failure, reached) => (.error failure, reached)
    | (.ok relative, reached) =>
      let (remaining, final) := marshalArguments schedule words reached
      (remaining.map (relative :: ·), final)

/-- Protocol 28's `Vm::invoke_function_raw` argument prefix. The declared
sizes are 24 for the vector header, 16 per wasmi value, and 8 per relative
object reference. No callee code executes in this prefix. -/
def prepareVmArguments (schedule : Schedule) (args : List Word) : Step (List Word) := fun state =>
  let bytes := satMul 16 (UInt64.ofNat args.length)
  match charge schedule 2 24 state with
  | (.error failure, reached) => (.error failure, reached)
  | (.ok (), afterHeader) =>
    match charge schedule 1 bytes afterHeader with
    | (.error failure, reached) => (.error failure, reached)
    | (.ok (), afterAllocation) =>
      match charge schedule 2 bytes afterAllocation with
      | (.error failure, reached) => (.error failure, reached)
      | (.ok (), afterCopy) => marshalArguments schedule args afterCopy

theorem marshal_first_failure {schedule : Schedule} {word : Word} {rest : List Word}
    {start reached : State} {failure : Trap} (failed : absoluteToRelative schedule word start = (.error failure, reached)) :
    marshalArguments schedule (word :: rest) start = (.error failure, reached) := by
  simp [marshalArguments, failed]

theorem vm_arguments_as_marshaled
    (header : bulkCharge schedule meter 2 1 (some 24) = (.ok (), afterHeader))
    (allocate : bulkCharge schedule afterHeader 1 1 (some (satMul 16 (UInt64.ofNat args.length))) =
      (.ok (), afterAllocation))
    (copy : bulkCharge schedule afterAllocation 2 1 (some (satMul 16 (UInt64.ofNat args.length))) =
      (.ok (), afterCopy)) :
    prepareVmArguments schedule args (table, meter) = marshalArguments schedule args (table, afterCopy) := by
  simp [prepareVmArguments, charge, header, allocate, copy, Except.mapError]

/-- Resolve an absolute native reference using a typed view of the global
object table. This read is a proof projection, not a second Host operation. -/
def absoluteObject (absolute : GuestObjects.Table) (word : Word) : Except Trap GuestObjects.Object :=
  if isRelative word then .error invalidValue
  else
    match absolute[objectIndex word]? with
    | some object => if Value.rawTag word = object.tag then .ok object else .error invalidValue
    | none => .error invalidValue

def projectTable (absolute : GuestObjects.Table) (relative : RelativeTable) :
    Except Trap GuestObjects.Table :=
  relative.mapM (absoluteObject absolute)

private theorem projected_push (prior : projectTable absolute relative = .ok table)
    (appended : absoluteObject absolute word = .ok object) :
    projectTable absolute (relative.push word) = .ok (table.push object) := by
  simp only [projectTable] at prior ⊢
  rw [Array.push_eq_append, Array.mapM_append, prior]
  simp [appended, Bind.bind, Except.bind, Functor.map, Except.map, Pure.pure, Except.pure]

private theorem mapM_preserves_entries {decode : α → Except Trap β} {input : List α} {output : List β}
    (ran : input.mapM decode = .ok output) :
    input.length = output.length ∧ ∀ (i : Nat) x, input[i]? = some x →
      ∃ y, output[i]? = some y ∧ decode x = .ok y := by
  induction input generalizing output with
  | nil =>
    simp [Pure.pure, Except.pure] at ran
    subst output
    exact ⟨rfl, by simp⟩
  | cons x xs ih =>
    rw [List.mapM_cons] at ran
    cases decoded : decode x with
    | error failure => simp [decoded, Bind.bind, Except.bind] at ran
    | ok y =>
      cases rest : xs.mapM decode with
      | error failure => simp [decoded, rest, Bind.bind, Except.bind] at ran
      | ok ys =>
        simp [decoded, rest, Bind.bind, Except.bind, Pure.pure, Except.pure] at ran
        subst output
        obtain ⟨length, members⟩ := ih rest
        refine ⟨congrArg Nat.succ length, ?_⟩
        intro i value found
        cases i with
        | zero =>
          simp at found
          subst value
          exact ⟨y, rfl, decoded⟩
        | succ i =>
          obtain ⟨mapped, index, checked⟩ := members i value (by simpa using found)
          exact ⟨mapped, by simpa using index, checked⟩

private theorem projected_entries (projected : projectTable absolute relative = .ok table) :
    relative.size = table.size ∧ ∀ (i : Nat) word, relative[i]? = some word →
      ∃ object, table[i]? = some object ∧ absoluteObject absolute word = .ok object := by
  have mapped := congrArg (Functor.map Array.toList) projected
  have ran : relative.toList.mapM (absoluteObject absolute) = .ok table.toList := by
    change Array.toList <$> relative.mapM (absoluteObject absolute) = _ at mapped
    rw [Array.toList_mapM] at mapped
    exact mapped
  obtain ⟨length, entries⟩ := mapM_preserves_entries ran
  exact ⟨by simpa using length, by simpa only [Array.getElem?_toList] using entries⟩

private theorem absolute_object_fields (found : absoluteObject absolute word = .ok object) :
    isRelative word = false ∧ Value.rawTag word = object.tag := by
  unfold absoluteObject at found
  cases relative : isRelative word with
  | true => simp [relative] at found
  | false =>
    simp only [relative, Bool.false_eq_true, ite_false] at found
    split at found
    · rename_i candidate _
      split at found
      · rename_i sameTag
        cases found
        exact ⟨rfl, sameTag⟩
      · contradiction
    · contradiction

/-- At every existing relative slot the guest sees the exact object
identified by the native absolute word, with the same tag. -/
theorem projected_object_sdk_lookup
    (projected : projectTable absolute relative = .ok table)
    (existsInFrame : relative[i]? = some word) (fits : i < 2 ^ 31) :
    ∃ object, absoluteObject absolute word = .ok object ∧
      GuestObjects.lookup table (GuestObjects.reference i (Value.rawTag word)) = .ok object := by
  obtain ⟨_, entries⟩ := projected_entries projected
  obtain ⟨object, found, absoluteWord⟩ := entries i word existsInFrame
  have tag := (absolute_object_fields absoluteWord).2
  exact ⟨object, absoluteWord, by simp [GuestObjects.lookup_reference _ _ _ fits, tag, found]⟩

/-- At a newly allocated slot the typed guest view appends the object
identified by the native absolute word. -/
theorem translated_object_sdk_lookup
    (prior : projectTable absolute relative = .ok table)
    (absoluteWord : absoluteObject absolute word = .ok object)
    (tagged : (Value.rawTag word).isObject = true)
    (fits : relative.size < 2 ^ 31)
    (paid : bulkCharge schedule meter 1 1 (some 8) = (.ok (), reached)) :
    ∃ wire, absoluteToRelative schedule word (relative, meter) =
        (.ok wire, relative.push word, reached) ∧
      projectTable absolute (relative.push word) = .ok (table.push object) ∧
      GuestObjects.lookup (table.push object) wire = .ok object := by
  obtain ⟨absoluteParity, tag⟩ := absolute_object_fields absoluteWord
  refine ⟨_, absolute_word_to_relative tagged absoluteParity fits paid, projected_push prior absoluteWord, ?_⟩
  have sameSize := (projected_entries prior).1
  rw [sameSize, tag]
  exact GuestObjects.alloc_lookup table object (sameSize ▸ fits)

/-- A bridge output at SDK entry. An earlier error discards the relative
table and retains the reached meter. The typed projection is justified by
the correspondence between the native and modeled global object arrays. -/
def prepareSdkArguments (schedule : Schedule) (absolute : GuestObjects.Table)
    (args : List Word) (meter : Meter) : Except Trap (List Word × GuestObjects.Table) × Meter :=
  match prepareVmArguments schedule args (#[], meter) with
  | (.error failure, _, reached) => (.error failure, reached)
  | (.ok words, relative, reached) => ((projectTable absolute relative).map (words, ·), reached)

theorem vm_arguments_rejection_skips_sdk {failure : Trap} {relative : RelativeTable}
    (failed : prepareVmArguments schedule args (#[], start) = (.error failure, relative, reached)) :
    prepareSdkArguments schedule absolute args start = (.error failure, reached) := by
  simp [prepareSdkArguments, failed]

/-- The first action of Protocol 28's `Vm::metered_func_call`. A successful
charge precedes symbol resolution, export lookup, arity validation and
fuel handoff to wasmi. -/
def chargeVmEntry (schedule : Schedule) (meter : Meter) : Except Trap Unit × Meter :=
  let (result, reached) := bulkCharge schedule meter 13 1 none
  (result.mapError meterTrap, reached)

theorem vm_entry_charge_failure {failure : Budget.MeterError}
    (failed : bulkCharge schedule meter 13 1 none = (.error failure, reached)) :
    chargeVmEntry schedule meter = (.error (meterTrap failure), reached) := by
  simp [chargeVmEntry, failed, Except.mapError]

end SorobanLean.Host.NativeDispatchArguments
