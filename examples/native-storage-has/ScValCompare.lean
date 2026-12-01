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

open NativeStorageHas.Code.stellar_xdr.generated.ledger_key (LedgerKey)
open NativeStorageHas.Code.stellar_xdr.generated.contract_data_durability (ContractDataDurability)

abbrev ContractDataOrderKey := List Nat × RuntimeVal × Nat

def contractDataOrderKey (contract : MapLookup.ContractId) (value : RuntimeVal)
    (durability : ContractDataDurability) : ContractDataOrderKey :=
  (contract.val.map (·.val), value, MapLookup.durabilityRank durability)

section ContractDataOrder

local instance : Ord RuntimeVal := ⟨ValueOrder.compareValues⟩
local instance : Std.LawfulEqOrd RuntimeVal :=
  inferInstanceAs (Std.LawfulEqCmp ValueOrder.compareValues)
local instance : Std.TransOrd RuntimeVal :=
  inferInstanceAs (Std.TransCmp ValueOrder.compareValues)
attribute [local instance] lexOrd

/-- Compare the contract owner, decoded ScVal and durability in XDR order. -/
def compareContractDataOrder (a b : ContractDataOrderKey) : Ordering := compare a b

instance : Std.LawfulEqCmp compareContractDataOrder :=
  inferInstanceAs (Std.LawfulEqCmp (compare : ContractDataOrderKey → ContractDataOrderKey → Ordering))

instance : Std.TransCmp compareContractDataOrder :=
  inferInstanceAs (Std.TransCmp (compare : ContractDataOrderKey → ContractDataOrderKey → Ordering))

private theorem contract_data_order_components (left right : MapLookup.ContractId)
    (a b : RuntimeVal) (durA durB : ContractDataDurability) :
    compareContractDataOrder (contractDataOrderKey left a durA) (contractDataOrderKey right b durB) =
      (MapLookup.addressAgainstContract (.Contract left) right).then
        ((ValueOrder.compareValues a b).then (compare (MapLookup.durabilityRank durA) (MapLookup.durabilityRank durB))) := by
  have address :=
    List.compareLex_map_map (fun byte : Aeneas.Std.U8 => byte.val)
      (cmp' := compare) (cmp := fun a b => compare a.val b.val)
      (fun _ _ => rfl) (l₁ := left.val) (l₂ := right.val)
  unfold compareContractDataOrder contractDataOrderKey
  change (List.compareLex compare _ _).then _ = _
  rw [address]
  rfl

private theorem projected_comparison_success
    (left : ScValDecode.decode rawLeft = .ok a) (right : ScValDecode.decode rawRight = .ok b)
    (accepted : (compareProjected schedule depth remaining rawLeft rawRight meter).1 = .ok order) :
    order = ValueOrder.compareValues a b := by
  rw [projected_comparison_uses_decoded_values left right] at accepted
  exact compare_value_success schedule depth a b meter _ order (Prod.ext accepted rfl)

/-- The order result of a successful metered comparison is determined by
the canonical decoded keys. Charges and comparison failures stay in the
native execution. -/
theorem contract_data_order_success
    {schedule : Schedule} {depth : Nat} {remaining : MapLookup.ScValComparison}
    {left right : MapLookup.ContractId} {rawLeft rawRight : ByteArray} {a b : RuntimeVal}
    {durA durB : ContractDataDurability} {meter : Meter} {order : Ordering}
    (leftDecoded : ScValDecode.decode rawLeft = .ok a)
    (rightDecoded : ScValDecode.decode rawRight = .ok b)
    (accepted : (MapLookup.compareContractData schedule (compareProjected schedule depth remaining)
      right rawRight durB (NativeStorageHas.Bridge.contractDataKey (.Contract left) rawLeft durA) meter).1 =
        .ok order) :
    order = compareContractDataOrder (contractDataOrderKey left a durA) (contractDataOrderKey right b durB) := by
  rw [contract_data_order_components]
  refine MapLookup.contract_data_comparison_success (probe := ⟨.Contract left, rawLeft, durA⟩) ?_ accepted
  exact fun _ _ compared => projected_comparison_success leftDecoded rightDecoded compared

private theorem contract_id_bytes_injective {a b : MapLookup.ContractId}
    (same : a.val.map (fun x => x.val) = b.val.map (fun x => x.val)) : a = b := by
  apply Aeneas.Std.Array.ext
  exact List.map_inj_right (fun x y same => by
    exact Aeneas.Std.UScalar.eq_of_val_eq same) |>.mp same

/-- An equal comparison of canonical contract-data keys identifies the
same encoded ledger key, including temporary and persistent durability. -/
private theorem contract_address_equal_identifies_key
    {schedule : Schedule} {depth : Nat} {remaining : MapLookup.ScValComparison}
    {left right : MapLookup.ContractId} {rawLeft rawRight : ByteArray} {a b : RuntimeVal}
    {durA durB : ContractDataDurability} {meter : Meter}
    (leftDecoded : ScValDecode.decode rawLeft = .ok a)
    (rightDecoded : ScValDecode.decode rawRight = .ok b)
    (leftEncoded : ScValEncode.encode a = rawLeft)
    (rightEncoded : ScValEncode.encode b = rawRight)
    (accepted : (MapLookup.compareContractData schedule (compareProjected schedule depth remaining)
      right rawRight durB (NativeStorageHas.Bridge.contractDataKey (.Contract left) rawLeft durA) meter).1 =
        .ok .eq) :
    NativeStorageHas.Bridge.contractDataKey (.Contract left) rawLeft durA =
      NativeStorageHas.Bridge.contractDataKey (.Contract right) rawRight durB := by
  have order := contract_data_order_success leftDecoded rightDecoded accepted
  have same := Std.LawfulEqCmp.eq_of_compare (cmp := compareContractDataOrder) order.symm
  have owner := contract_id_bytes_injective (congrArg Prod.fst same)
  have value : a = b := congrArg (fun key : ContractDataOrderKey => key.2.1) same
  have rank : MapLookup.durabilityRank durA = MapLookup.durabilityRank durB :=
    congrArg (fun key : ContractDataOrderKey => key.2.2) same
  have durability : durA = durB := by cases durA <;> cases durB <;> simp_all [MapLookup.durabilityRank]
  rw [owner, ← leftEncoded, ← rightEncoded, value, durability]

/-- Equal comparison identifies the same canonical ledger row in both
durabilities, even if the probe's owner address has a different XDR variant. -/
theorem contract_data_equal_identifies_key
    {schedule : Schedule} {depth : Nat} {remaining : MapLookup.ScValComparison}
    {right : MapLookup.ContractId} {rawRight : ByteArray} {a b : RuntimeVal}
    {probe : NativeStorageHas.Code.stellar_xdr.generated.ledger_key_contract_data.LedgerKeyContractData}
    {durability : ContractDataDurability} {meter : Meter}
    (leftDecoded : ScValDecode.decode probe.key = .ok a)
    (rightDecoded : ScValDecode.decode rawRight = .ok b)
    (leftEncoded : ScValEncode.encode a = probe.key)
    (rightEncoded : ScValEncode.encode b = rawRight)
    (accepted : (MapLookup.compareContractData schedule (compareProjected schedule depth remaining)
      right rawRight durability (.ContractData probe) meter).1 = .ok .eq) :
    LedgerKey.ContractData probe = NativeStorageHas.Bridge.contractDataKey (.Contract right) rawRight durability := by
  rcases probe with ⟨owner, rawLeft, durA⟩
  have observed := MapLookup.contract_data_comparison_success
    (fun _ _ h => projected_comparison_success leftDecoded rightDecoded h) accepted
  cases owner with
  | Contract left => exact contract_address_equal_identifies_key leftDecoded rightDecoded leftEncoded rightEncoded accepted
  | _ => simp [MapLookup.addressAgainstContract] at observed

end ContractDataOrder

end NativeStorageHas.ScValCompare
