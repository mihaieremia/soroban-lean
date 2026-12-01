import NativeStorageHas.MapLookup
import SorobanLean.Host.ScValDecode
import SorobanLean.Host.ValueOrder

namespace NativeStorageHas.ScValCompare

open SorobanLean.Host SorobanLean.Host.Budget
open NativeStorageHas.Code.host.error (HostError)

private abbrev Step := Except HostError Ordering × Meter

def depthError : HostError := ⟨2, 5⟩

private def copyInput (entrySize : UInt64) (left right : Nat) : UInt64 :=
  satMul entrySize (UInt64.ofNat (min left right))

private def charge (schedule : Schedule) (kind : CostType) (input : UInt64)
    (meter : Meter) (next : Meter → Step) : Step :=
  match bulkCharge schedule meter kind KeyAllocationMir.iterations (some input) with
  | (.error failure, charged) => (.error (MapLookup.meterError failure), charged)
  | (.ok (), charged) => next charged

private def scalarSize : RuntimeVal → UInt64
  | .bool _ => MapLookupMir.sizebool
  | .error _ => MapLookupMir.sizeScError
  | .u32 _ => MapLookupMir.sizeu32
  | .i32 _ => MapLookupMir.sizei32
  | .u64 _ => MapLookupMir.sizeu64
  | .i64 _ => MapLookupMir.sizei64
  | .timepoint _ => MapLookupMir.sizeTimePoint
  | .duration _ => MapLookupMir.sizeDuration
  | .int128 .unsigned _ => MapLookupMir.sizeUInt128Parts
  | .int128 .signed _ => MapLookupMir.sizeInt128Parts
  | .int256 .unsigned _ => MapLookupMir.sizeUInt256Parts
  | .int256 .signed _ => MapLookupMir.sizeInt256Parts
  | .address _ | .contractAddress _ | .muxedAccount .. | .muxedContract .. => MapLookupMir.addressSize
  | .bytes bytes | .string bytes | .symbol bytes | .executableTag bytes => UInt64.ofNat bytes.size
  | .void | .vector _ | .map _ => 0

mutual
  /-- Each represented ScVal consumes one level of depth during its comparison.
  A sibling starts with the same depth allowance even after nested comparisons. -/
  def compareValue (schedule : Schedule) (depth : Nat) (a b : RuntimeVal) (meter : Meter) : Step :=
    match depth with
    | 0 => (.error depthError, meter)
    | childDepth + 1 =>
      match a, b with
      | .vector left, .vector right =>
        charge schedule MapLookupMir.kind (copyInput MapLookupMir.sizeScVal left.length right.length) meter
          (compareItems schedule childDepth left right)
      | .map left, .map right =>
        charge schedule MapLookupMir.kind (copyInput MapLookupMir.sizeScMapEntry left.length right.length) meter
          (compareItems schedule childDepth (ValueOrder.flattenMap left) (ValueOrder.flattenMap right))
      | .void, .void => (.ok .eq, meter)
      | left, right =>
        if ValueOrder.typeRank left = ValueOrder.typeRank right then
          charge schedule MapLookupMir.compareKind (min (scalarSize left) (scalarSize right)) meter
            (fun charged => (.ok (ValueOrder.compareValues left right), charged))
        else (.ok (compare (ValueOrder.typeRank left) (ValueOrder.typeRank right)), meter)
  termination_by sizeOf a
  decreasing_by
    all_goals simp

  def compareItems (schedule : Schedule) (depth : Nat) (a b : List RuntimeVal) (meter : Meter) : Step :=
    match a, b with
    | [], [] => (.ok .eq, meter)
    | [], _ :: _ => (.ok .lt, meter)
    | _ :: _, [] => (.ok .gt, meter)
    | left :: rest, right :: tail =>
      match compareValue schedule depth left right meter with
      | (.ok .eq, compared) => compareItems schedule depth rest tail compared
      | result => result
  termination_by sizeOf a
  decreasing_by all_goals first | (simp_wf; done) | (simp_wf; omega)
end

/-- The XDR decoding here is a proof projection of the native typed values.
Rust has already constructed the values and comparison does not pay XDR costs.
Values outside RuntimeVal still use the supplied native projection. -/
def compareProjected (schedule : Schedule) (depth : Nat) (remaining : MapLookup.ScValComparison) :
    MapLookup.ScValComparison := fun a b meter =>
  match ScValDecode.decode a, ScValDecode.decode b with
  | .ok left, .ok right => compareValue schedule depth left right meter
  | _, _ => remaining a b meter

theorem projected_comparison_uses_decoded_values
    (left : ScValDecode.decode a = .ok decodedA) (right : ScValDecode.decode b = .ok decodedB) :
    compareProjected schedule depth remaining a b meter = compareValue schedule depth decodedA decodedB meter := by
  simp [compareProjected, left, right]

theorem depth_exhaustion_precedes_comparison :
    compareValue schedule 0 a b meter = (.error depthError, meter) := by
  rw [compareValue]

theorem vector_copy_failure_precedes_elements {failure : MeterError} {charged : Meter}
    (failed : bulkCharge schedule meter MapLookupMir.kind KeyAllocationMir.iterations
      (some (copyInput MapLookupMir.sizeScVal left.length right.length)) = (.error failure, charged)) :
    compareValue schedule (depth + 1) (.vector left) (.vector right) meter =
      (.error (MapLookup.meterError failure), charged) := by
  rw [compareValue]
  simp [charge, failed]

theorem map_copy_failure_precedes_entries {failure : MeterError} {charged : Meter}
    (failed : bulkCharge schedule meter MapLookupMir.kind KeyAllocationMir.iterations
      (some (copyInput MapLookupMir.sizeScMapEntry left.length right.length)) = (.error failure, charged)) :
    compareValue schedule (depth + 1) (.map left) (.map right) meter =
      (.error (MapLookup.meterError failure), charged) := by
  rw [compareValue]
  simp [charge, failed]

theorem element_error_precedes_tail
    (failed : compareValue schedule depth left right meter = (.error error, compared)) :
    compareItems schedule depth (left :: rest) (right :: tail) meter = (.error error, compared) := by
  rw [compareItems, failed]

private theorem charged_then_succeeded
    (succeeded : charge schedule kind input meter next = (.ok order, final)) :
    ∃ charged, next charged = (.ok order, final) := by
  unfold charge at succeeded
  split at succeeded
  · simp at succeeded
  · exact ⟨_, succeeded⟩

mutual
  /-- Metering can stop a comparison. Every successful comparison agrees
  with the shared XDR value ordering, including nested map keys and values. -/
  theorem compare_value_success (schedule : Schedule) (depth : Nat) (a b : RuntimeVal) (meter final : Meter)
      (order : Ordering) (succeeded : compareValue schedule depth a b meter = (.ok order, final)) :
      order = ValueOrder.compareValues a b := by
    cases depth with
    | zero => simp [compareValue] at succeeded
    | succ depth =>
      rw [compareValue.eq_def] at succeeded
      dsimp only at succeeded
      split at succeeded
      · obtain ⟨charged, next⟩ := charged_then_succeeded succeeded
        rw [ValueOrder.compareValues]
        exact compare_items_success schedule depth _ _ charged final order next
      · obtain ⟨charged, next⟩ := charged_then_succeeded succeeded
        rw [ValueOrder.compareValues_map]
        exact compare_items_success schedule depth _ _ charged final order next
      · simpa [ValueOrder.compareValues] using (congrArg Prod.fst succeeded).symm
      · split at succeeded
        · obtain ⟨_, next⟩ := charged_then_succeeded succeeded
          simpa using (congrArg Prod.fst next).symm
        · rw [ValueOrder.compareValues_of_rank_ne _ _ ‹_ ≠ _›]
          simpa using (congrArg Prod.fst succeeded).symm
  termination_by sizeOf a
  decreasing_by
    all_goals subst_vars
    all_goals simp

  theorem compare_items_success (schedule : Schedule) (depth : Nat) (a b : List RuntimeVal) (meter final : Meter)
      (order : Ordering) (succeeded : compareItems schedule depth a b meter = (.ok order, final)) :
      order = ValueOrder.compareVector a b := by
    cases a <;> cases b
    all_goals rw [compareItems] at succeeded
    all_goals rw [ValueOrder.compareVector]
    all_goals try (simpa using (congrArg Prod.fst succeeded).symm)
    rename_i left rest right tail
    cases head : compareValue schedule depth left right meter with
    | mk verdict compared =>
      rw [head] at succeeded
      cases verdict with
      | error error => simp at succeeded
      | ok first =>
        rw [← compare_value_success schedule depth left right meter compared first head]
        cases first
        · simpa using (congrArg Prod.fst succeeded).symm
        · exact compare_items_success schedule depth rest tail compared final order succeeded
        · simpa using (congrArg Prod.fst succeeded).symm
  termination_by sizeOf a
  decreasing_by all_goals first | (subst_vars; simp_wf; done) | (subst_vars; simp_wf; omega)
end

end NativeStorageHas.ScValCompare
