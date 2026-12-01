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

/-- The two storage-only discriminants have no guest Val. -/
inductive KeyScVal where
  | guest (value : RuntimeVal)
  | instanceMarker
  | nonce (bits : BitVec 64)

def encodeKeyScVal : KeyScVal → ByteArray
  | .guest value => ScValEncode.encode value
  | .instanceMarker => ScValEncode.writeU32 20
  | .nonce bits => ScValEncode.writeU32 21 ++ ScValEncode.writeBE 8 bits.toNat

def decodeKeyScVal (raw : ByteArray) : Option KeyScVal :=
  match ScValDecode.decode raw with
  | .ok value => some (.guest value)
  | .error _ =>
    if raw = encodeKeyScVal .instanceMarker then some .instanceMarker
    else
      match (ScValDecode.readBE 8).run ⟨raw, 4⟩ with
      | .error _ => none
      | .ok (bits, _) =>
        let value := KeyScVal.nonce (BitVec.ofNat 64 bits)
        if raw = encodeKeyScVal value then some value else none

private def keyScValRank : KeyScVal → Nat
  | .guest value => ValueOrder.typeRank value
  | .instanceMarker => 20
  | .nonce _ => 21

/-- Storage-only comparisons share the ScVal depth check. The instance
marker has no payload charge, and a nonce pair charges ScNonceKey's
declared comparison size before comparing the signed nonce field. -/
def compareKeyScVal (schedule : Schedule) (depth : Nat) (a b : KeyScVal) (meter : Meter) : Step :=
  match a, b with
  | .guest left, .guest right => compareValue schedule depth left right meter
  | _, _ =>
    match depth with
    | 0 => (.error depthError, meter)
    | _ + 1 =>
      match a, b with
      | .nonce left, .nonce right =>
        charge schedule MapLookupMir.compareKind MapLookupMir.sizeScNonceKey meter
          (fun charged => (.ok (compare left.toInt right.toInt), charged))
      | _, _ => (.ok (compare (keyScValRank a) (keyScValRank b)), meter)

/-- The XDR decoding projects the native typed values. The native
comparator does not charge XDR decoding. The supplied callback covers
ScVals outside the represented ledger-key variants. -/
def compareProjected (schedule : Schedule) (depth : Nat) (remaining : MapLookup.ScValComparison) :
    MapLookup.ScValComparison := fun a b meter =>
  match decodeKeyScVal a, decodeKeyScVal b with
  | some left, some right => compareKeyScVal schedule depth left right meter
  | _, _ => remaining a b meter

theorem projected_comparison_uses_decoded_values
    (left : ScValDecode.decode a = .ok decodedA) (right : ScValDecode.decode b = .ok decodedB) :
    compareProjected schedule depth remaining a b meter = compareValue schedule depth decodedA decodedB meter := by
  simp [compareProjected, decodeKeyScVal, left, right, compareKeyScVal]

private theorem then_read {reader : ScValDecode.Reader α} {next : α → ScValDecode.Reader β}
    (read : reader.run before = .ok (value, after)) :
    ((reader >>= next).run before) = (next value).run after := by
  change (reader.run before >>= _) = _
  rw [read]
  rfl

theorem decode_storage_instance_marker :
    decodeKeyScVal (encodeKeyScVal .instanceMarker) = some .instanceMarker := by
  let bytes := encodeKeyScVal .instanceMarker
  have rejected : ScValDecode.decode bytes = .error .unexpectedType := by
    apply ScValDecode.decode_consumed_input bytes (.error .unexpectedType) ⟨bytes, 4⟩
    · have tag : ScValDecode.readU32.run ⟨bytes, 0⟩ = .ok (20, ⟨bytes, 4⟩) := by
        simpa [bytes, encodeKeyScVal, ScValDecode.readU32, ScValEncode.writeU32] using
          ScValDecode.readBE_written ByteArray.empty ByteArray.empty 4 20
      unfold ScValDecode.parsePrefix ScValDecode.xdrDepthLimit
      rw [ScValDecode.readValue,
        then_read (next := _) (value := ()) (after := ⟨bytes, 0⟩) (by rfl), then_read tag]
      rfl
    · simp [bytes, encodeKeyScVal, ScValEncode.writeU32]
  simp [decodeKeyScVal, rejected, bytes]

private theorem nonce_payload_read (bits : BitVec 64) :
    (ScValDecode.readBE 8).run ⟨encodeKeyScVal (.nonce bits), 4⟩ =
      .ok (bits.toNat, ⟨encodeKeyScVal (.nonce bits), 12⟩) := by
  have fits : bits.toNat < 256^8 := bits.isLt
  have read := ScValDecode.readBE_written (ScValEncode.writeU32 21) ByteArray.empty 8 bits.toNat
  dsimp only at read
  rw [Nat.mod_eq_of_lt fits] at read
  simpa [encodeKeyScVal, ScValEncode.writeU32] using read

private theorem guest_decode_nonce_rejected (bits : BitVec 64) :
    ScValDecode.decode (encodeKeyScVal (.nonce bits)) = .error .unexpectedType := by
  let bytes := encodeKeyScVal (.nonce bits)
  apply ScValDecode.decode_consumed_input bytes (.error .unexpectedType) ⟨bytes, 12⟩
  · have tag : ScValDecode.readU32.run ⟨bytes, 0⟩ = .ok (21, ⟨bytes, 4⟩) := by
      simpa [bytes, encodeKeyScVal, ScValDecode.readU32, ScValEncode.writeU32] using
        ScValDecode.readBE_written ByteArray.empty (ScValEncode.writeBE 8 bits.toNat) 4 21
    unfold ScValDecode.parsePrefix ScValDecode.xdrDepthLimit
    rw [ScValDecode.readValue,
      then_read (next := _) (value := ()) (after := ⟨bytes, 0⟩) (by rfl), then_read tag]
    erw [then_read (nonce_payload_read bits)]
    rfl
  · simp [bytes, encodeKeyScVal, ScValEncode.writeU32]

/-- Every signed nonce bit pattern is a canonical storage key, and
its encoding remains outside the guest runtime value domain. -/
theorem decode_storage_nonce (bits : BitVec 64) :
    decodeKeyScVal (encodeKeyScVal (.nonce bits)) = some (.nonce bits) := by
  have distinct : encodeKeyScVal (.nonce bits) ≠ encodeKeyScVal .instanceMarker := by
    intro same
    have sizes := congrArg ByteArray.size same
    simp [encodeKeyScVal, ScValEncode.writeU32] at sizes
  simp [decodeKeyScVal, guest_decode_nonce_rejected, distinct, nonce_payload_read]

theorem projected_nonce_comparison (left right : BitVec 64) :
    compareProjected schedule (depth + 1) remaining
      (encodeKeyScVal (.nonce left)) (encodeKeyScVal (.nonce right)) meter =
      (match MapLookup.fixedCompareCharge schedule meter MapLookupMir.sizeScNonceKey with
       | (.error failure, charged) => (.error (MapLookup.meterError failure), charged)
       | (.ok (), charged) => (.ok (compare left.toInt right.toInt), charged)) := by
  simp [compareProjected, decode_storage_nonce, compareKeyScVal, charge, MapLookup.fixedCompareCharge]

theorem projected_instance_marker_comparison :
    compareProjected schedule (depth + 1) remaining
      (encodeKeyScVal .instanceMarker) (encodeKeyScVal .instanceMarker) meter = (.ok .eq, meter) := by
  simp [compareProjected, decode_storage_instance_marker, compareKeyScVal, keyScValRank]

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

section ContractDataOrder

local instance : Ord RuntimeVal := ⟨ValueOrder.compareValues⟩
local instance : Std.LawfulEqOrd RuntimeVal :=
  inferInstanceAs (Std.LawfulEqCmp ValueOrder.compareValues)
local instance : Std.TransOrd RuntimeVal :=
  inferInstanceAs (Std.TransCmp ValueOrder.compareValues)
attribute [local instance] lexOrd

abbrev KeyScValOrderKey := Nat × RuntimeVal × Int

/-- The discriminant orders different ScVal variants. The payload orders
equal variants, with a signed integer for nonce keys. -/
def keyScValOrderKey : KeyScVal → KeyScValOrderKey
  | .guest value => (ValueOrder.typeRank value, value, 0)
  | .instanceMarker => (20, .void, 0)
  | .nonce bits => (21, .void, bits.toInt)

def compareKeyScValOrder (a b : KeyScValOrderKey) : Ordering := compare a b

private theorem guest_key_order (a b : RuntimeVal) :
    compareKeyScValOrder (keyScValOrderKey (.guest a)) (keyScValOrderKey (.guest b)) =
      ValueOrder.compareValues a b := by
  change (compare (ValueOrder.typeRank a) (ValueOrder.typeRank b)).then
    ((ValueOrder.compareValues a b).then (compare (0 : Int) 0)) = _
  by_cases same : ValueOrder.typeRank a = ValueOrder.typeRank b
  · rw [same]
    cases ValueOrder.compareValues a b <;> simp
  · rw [ValueOrder.compareValues_of_rank_ne a b same]
    cases ranked : compare (ValueOrder.typeRank a) (ValueOrder.typeRank b)
    · rfl
    · exact (same (Nat.compare_eq_eq.mp ranked)).elim
    · rfl

private theorem guest_key_discriminant (value : RuntimeVal) :
    ValueOrder.typeRank value ≠ 20 ∧ ValueOrder.typeRank value ≠ 21 := by
  cases value <;> simp [ValueOrder.typeRank] <;> split <;> decide

private theorem key_order_components (a b : KeyScVal) :
    compareKeyScValOrder (keyScValOrderKey a) (keyScValOrderKey b) =
      match a, b with
      | .guest left, .guest right => ValueOrder.compareValues left right
      | .nonce left, .nonce right => compare left.toInt right.toInt
      | _, _ => compare (keyScValRank a) (keyScValRank b) := by
  have payload {left right : KeyScVal} (different : keyScValRank left ≠ keyScValRank right) :
      compareKeyScValOrder (keyScValOrderKey left) (keyScValOrderKey right) =
        compare (keyScValRank left) (keyScValRank right) := by
    have rank (key : KeyScVal) : (keyScValOrderKey key).1 = keyScValRank key := by cases key <;> rfl
    change (compare (keyScValOrderKey left).1 (keyScValOrderKey right).1).then _ = _
    rw [rank, rank]
    cases checked : compare (keyScValRank left) (keyScValRank right)
    · rfl
    · exact (different (Nat.compare_eq_eq.mp checked)).elim
    · rfl
  cases a <;> cases b
  · exact guest_key_order _ _
  · exact payload (guest_key_discriminant _).1
  · exact payload (guest_key_discriminant _).2
  · exact payload (Ne.symm (guest_key_discriminant _).1)
  · change (compare (20 : Nat) 20).then
      ((ValueOrder.compareValues .void .void).then (compare (0 : Int) 0)) = _
    simp [keyScValRank]
  · rfl
  · exact payload (Ne.symm (guest_key_discriminant _).2)
  · rfl
  · rename_i left right
    change (compare (21 : Nat) 21).then
      ((ValueOrder.compareValues .void .void).then (compare left.toInt right.toInt)) = _
    simp

/-- Every recognized key comparison agrees with the same pure order.
The theorem retains the native comparator's depth and budget failure
branches by requiring a successful result. -/
theorem key_scval_comparison_success
    (accepted : compareKeyScVal schedule depth a b meter = (.ok order, final)) :
    order = compareKeyScValOrder (keyScValOrderKey a) (keyScValOrderKey b) := by
  rw [key_order_components]
  cases a <;> cases b <;> simp only [compareKeyScVal] at accepted ⊢
  · exact compare_value_success _ _ _ _ _ _ _ accepted
  all_goals
    cases depth with
    | zero => simp at accepted
    | succ depth =>
      first
      | exact (Except.ok.inj (congrArg Prod.fst accepted)).symm
      | obtain ⟨_, charged⟩ := charged_then_succeeded accepted
        exact (Except.ok.inj (congrArg Prod.fst charged)).symm

theorem projected_key_comparison_success
    (left : decodeKeyScVal rawLeft = some a) (right : decodeKeyScVal rawRight = some b)
    (accepted : (compareProjected schedule depth remaining rawLeft rawRight meter).1 = .ok order) :
    order = compareKeyScValOrder (keyScValOrderKey a) (keyScValOrderKey b) := by
  simp only [compareProjected, left, right] at accepted
  exact key_scval_comparison_success (Prod.ext accepted rfl)


private theorem projected_comparison_success
    (left : ScValDecode.decode rawLeft = .ok a) (right : ScValDecode.decode rawRight = .ok b)
    (accepted : (compareProjected schedule depth remaining rawLeft rawRight meter).1 = .ok order) :
    order = ValueOrder.compareValues a b := by
  rw [projected_comparison_uses_decoded_values left right] at accepted
  exact compare_value_success schedule depth a b meter _ order (Prod.ext accepted rfl)

private theorem contract_id_bytes_injective {a b : MapLookup.ContractId}
    (same : a.val.map (fun x => x.val) = b.val.map (fun x => x.val)) : a = b := by
  apply Aeneas.Std.Array.ext
  exact List.map_inj_right (fun x y same => by
    exact Aeneas.Std.UScalar.eq_of_val_eq same) |>.mp same

open NativeStorageHas.Code.stellar_xdr.generated.sc_address (ScAddress)

/-- XDR address order compares the variant, then the payload fields in
declaration order. Only muxed accounts have the leading integer field. -/
abbrev AddressOrderKey := Nat × Nat × List Nat

private def claimableBalanceBytes :
    NativeStorageHas.Code.stellar_xdr.generated.claimable_balance_id.ClaimableBalanceId → List Nat
  | .ClaimableBalanceIdTypeV0 hash => MapLookup.keyBytes hash

private def addressOrderKey : ScAddress → AddressOrderKey
  | .Account account => (0, 0, MapLookup.publicKeyBytes account)
  | .Contract id => (1, 0, MapLookup.keyBytes id)
  | .MuxedAccount muxed => (2, muxed.id.val, MapLookup.keyBytes muxed.ed25519)
  | .ClaimableBalance id => (3, 0, claimableBalanceBytes id)
  | .LiquidityPool hash => (4, 0, MapLookup.keyBytes hash)

abbrev OwnedDataOrderKey := AddressOrderKey × KeyScValOrderKey × Nat

def ownedDataOrderKey (owner : ScAddress) (value : KeyScVal) (durability : ContractDataDurability) :
    OwnedDataOrderKey :=
  (addressOrderKey owner, keyScValOrderKey value, MapLookup.durabilityRank durability)

def compareOwnedDataOrder (a b : OwnedDataOrderKey) : Ordering := compare a b

instance : Std.LawfulEqCmp compareOwnedDataOrder :=
  inferInstanceAs (Std.LawfulEqCmp (compare : OwnedDataOrderKey → OwnedDataOrderKey → Ordering))

def compareOwnedData (schedule : Schedule) (depth : Nat) (remaining : MapLookup.ScValComparison)
    (owner : ScAddress) (raw : ByteArray) (durability : ContractDataDurability) : MapLookup.KeyComparison LedgerKey :=
  match owner with
  | .Account id => MapLookup.compareAccountData schedule (compareProjected schedule depth remaining) id raw durability
  | .Contract id => MapLookup.compareContractData schedule (compareProjected schedule depth remaining) id raw durability
  | _ => MapLookup.compareDataWithOwnerOrder schedule (compareProjected schedule depth remaining)
      (fun probe => compare (addressOrderKey probe) (addressOrderKey owner)) raw durability

private theorem compare_owner_key_components (left right : ScAddress) :
    compare (addressOrderKey left) (addressOrderKey right) =
      match right with
      | .Account id => MapLookup.addressAgainstAccount left id
      | .Contract id => MapLookup.addressAgainstContract left id
      | _ => compare (addressOrderKey left) (addressOrderKey right) := by
  have bytes (a b : MapLookup.ContractId) :
      compare (MapLookup.keyBytes a) (MapLookup.keyBytes b) =
        List.compareLex (fun x y : Aeneas.Std.U8 => compare x.val y.val) a.val b.val :=
    List.compareLex_map_map (fun byte : Aeneas.Std.U8 => byte.val) (fun _ _ => rfl)
  cases left <;> cases right <;> try rfl
  · rename_i a b
    cases a
    cases b
    exact bytes _ _
  · exact bytes _ _

/-- All recognized storage keys use the same order across XDR address
variants, ordinary ScVals, instance markers, and nonces. -/
theorem owned_data_key_order_success
    {schedule : Schedule} {depth : Nat} {remaining : MapLookup.ScValComparison}
    {left right : ScAddress} {rawLeft rawRight : ByteArray} {a b : KeyScVal}
    {durA durB : ContractDataDurability} {meter : Meter} {order : Ordering}
    (leftDecoded : decodeKeyScVal rawLeft = some a)
    (rightDecoded : decodeKeyScVal rawRight = some b)
    (accepted : (compareOwnedData schedule depth remaining right rawRight durB
      (NativeStorageHas.Bridge.contractDataKey left rawLeft durA) meter).1 = .ok order) :
    order = compareOwnedDataOrder (ownedDataOrderKey left a durA) (ownedDataOrderKey right b durB) := by
  change order = (compare (addressOrderKey left) (addressOrderKey right)).then
    ((compareKeyScValOrder (keyScValOrderKey a) (keyScValOrderKey b)).then
      (compare (MapLookup.durabilityRank durA) (MapLookup.durabilityRank durB)))
  rw [compare_owner_key_components]
  cases right
  · exact MapLookup.account_data_comparison_success
      (probe := ⟨left, rawLeft, durA⟩)
      (fun _ _ ran => projected_key_comparison_success leftDecoded rightDecoded ran) accepted
  · exact MapLookup.contract_data_comparison_success
      (probe := ⟨left, rawLeft, durA⟩)
      (fun _ _ ran => projected_key_comparison_success leftDecoded rightDecoded ran) accepted
  all_goals
    exact MapLookup.data_with_owner_order_comparison_success
      (probe := ⟨left, rawLeft, durA⟩)
      (fun _ _ ran => projected_key_comparison_success leftDecoded rightDecoded ran) accepted

private theorem owner_order_key_injective {a b : ScAddress}
    (same : addressOrderKey a = addressOrderKey b) : a = b := by
  have tag := congrArg Prod.fst same
  have bytes := congrArg (fun key : AddressOrderKey => key.2.2) same
  cases a <;> cases b <;> simp [addressOrderKey] at tag
  · exact congrArg ScAddress.Account (MapLookup.public_key_bytes_injective bytes)
  · exact congrArg ScAddress.Contract (MapLookup.key_bytes_injective bytes)
  · rename_i a b
    rcases a with ⟨aId, aKey⟩
    rcases b with ⟨bId, bKey⟩
    have id : aId = bId := Aeneas.Std.UScalar.eq_of_val_eq
      (congrArg (fun key : AddressOrderKey => key.2.1) same)
    have key : aKey = bKey := MapLookup.key_bytes_injective bytes
    subst bId bKey
    rfl
  · rename_i a b
    cases a
    cases b
    exact congrArg ScAddress.ClaimableBalance (congrArg _ (MapLookup.key_bytes_injective bytes))
  · exact congrArg ScAddress.LiquidityPool (MapLookup.key_bytes_injective bytes)

private theorem key_scval_order_key_injective {a b : KeyScVal}
    (same : keyScValOrderKey a = keyScValOrderKey b) : a = b := by
  have tag := congrArg Prod.fst same
  cases a <;> cases b
  · exact congrArg KeyScVal.guest (congrArg (fun key : KeyScValOrderKey => key.2.1) same)
  · exact ((guest_key_discriminant _).1 tag).elim
  · exact ((guest_key_discriminant _).2 tag).elim
  · exact ((guest_key_discriminant _).1 tag.symm).elim
  · rfl
  · cases tag
  · exact ((guest_key_discriminant _).2 tag.symm).elim
  · cases tag
  · exact congrArg KeyScVal.nonce (BitVec.toInt_inj.mp (congrArg (fun key : KeyScValOrderKey => key.2.2) same))

/-- Canonical recognized inputs compare equal exactly at the same row. -/
theorem owned_data_key_equal_identifies_key
    {schedule : Schedule} {depth : Nat} {remaining : MapLookup.ScValComparison}
    {left right : ScAddress} {a b : KeyScVal} {durA durB : ContractDataDurability} {meter : Meter}
    (leftDecoded : decodeKeyScVal (encodeKeyScVal a) = some a)
    (rightDecoded : decodeKeyScVal (encodeKeyScVal b) = some b)
    (accepted : (compareOwnedData schedule depth remaining right (encodeKeyScVal b) durB
      (NativeStorageHas.Bridge.contractDataKey left (encodeKeyScVal a) durA) meter).1 = .ok .eq) :
    NativeStorageHas.Bridge.contractDataKey left (encodeKeyScVal a) durA =
      NativeStorageHas.Bridge.contractDataKey right (encodeKeyScVal b) durB := by
  have order := owned_data_key_order_success leftDecoded rightDecoded accepted
  have same := Std.LawfulEqCmp.eq_of_compare (cmp := compareOwnedDataOrder) order.symm
  have owner := owner_order_key_injective (congrArg Prod.fst same)
  have value : a = b := key_scval_order_key_injective (congrArg (fun key : OwnedDataOrderKey => key.2.1) same)
  have rank : MapLookup.durabilityRank durA = MapLookup.durabilityRank durB :=
    congrArg (fun key : OwnedDataOrderKey => key.2.2) same
  have durability : durA = durB := by cases durA <;> cases durB <;> simp_all [MapLookup.durabilityRank]
  rw [owner, value, durability]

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
  | Contract left =>
    change ScValEncode.encode a = rawLeft at leftEncoded
    rw [← leftEncoded, ← rightEncoded] at accepted ⊢
    have leftRoundTrip : decodeKeyScVal (encodeKeyScVal (.guest a)) = some (.guest a) := by
      simp [decodeKeyScVal, encodeKeyScVal, leftEncoded, leftDecoded]
    have rightRoundTrip : decodeKeyScVal (encodeKeyScVal (.guest b)) = some (.guest b) := by
      simp [decodeKeyScVal, encodeKeyScVal, rightEncoded, rightDecoded]
    exact owned_data_key_equal_identifies_key (left := .Contract left) (right := .Contract right)
      leftRoundTrip rightRoundTrip accepted
  | _ => simp [MapLookup.addressAgainstContract] at observed

/-- A key represented by the native admission comparator. Contract data
retain the canonical encoded ScVal as well as its decoded interpretation. -/
inductive CanonicalLedgerKey : LedgerKey → Prop where
  | fixed {key} (recognized : MapLookup.fixedLedgerKey key = true) : CanonicalLedgerKey key
  | data (owner : ScAddress) (value : KeyScVal) (durability : ContractDataDurability)
      (roundTrip : decodeKeyScVal (encodeKeyScVal value) = some value) :
      CanonicalLedgerKey (NativeStorageHas.Bridge.contractDataKey owner (encodeKeyScVal value) durability)

abbrev LedgerOrderKey := MapLookup.LedgerKeyFields × Option OwnedDataOrderKey

private def dataOrderOf : LedgerKey → Option OwnedDataOrderKey
  | .ContractData row =>
    (decodeKeyScVal row.key).map (fun value => ownedDataOrderKey row.contract value row.durability)
  | _ => none

def ledgerOrderKey (key : LedgerKey) : LedgerOrderKey := (MapLookup.ledgerKeyFields key, dataOrderOf key)

def compareLedgerOrder (a b : LedgerOrderKey) : Ordering := compare a b

instance : Std.LawfulEqCmp compareLedgerOrder :=
  inferInstanceAs (Std.LawfulEqCmp (compare : LedgerOrderKey → LedgerOrderKey → Ordering))

instance : Std.TransCmp compareLedgerOrder :=
  inferInstanceAs (Std.TransCmp (compare : LedgerOrderKey → LedgerOrderKey → Ordering))

def compareLedger (schedule : Schedule) (depth : Nat) (remaining : MapLookup.ScValComparison)
    (target : LedgerKey) : MapLookup.KeyComparison LedgerKey :=
  if MapLookup.fixedLedgerKey target then MapLookup.compareFixedLedgerKey schedule target
  else
    match target with
    | .ContractData row => compareOwnedData schedule depth remaining row.contract row.key row.durability
    | _ => fun _ meter => (.error NativeStorageHas.Bridge.internalError, meter)

private theorem fixed_key_data_order_empty (fixed : MapLookup.fixedLedgerKey key = true) :
    dataOrderOf key = none := by
  cases key <;> simp [MapLookup.fixedLedgerKey] at fixed <;> rfl

private theorem decoded_data_order {owner : ScAddress} {value : KeyScVal}
    (canonical : decodeKeyScVal (encodeKeyScVal value) = some value) :
    dataOrderOf (NativeStorageHas.Bridge.contractDataKey owner (encodeKeyScVal value) durability) =
      some (ownedDataOrderKey owner value durability) := by
  simp [dataOrderOf, NativeStorageHas.Bridge.contractDataKey, canonical]

private theorem compare_ledger_target_fixed (recognized : MapLookup.fixedLedgerKey target = true) :
    compareLedgerOrder (ledgerOrderKey probe) (ledgerOrderKey target) =
      MapLookup.compareLedgerKeyFields probe target := by
  change (MapLookup.compareLedgerKeyFields probe target).then
    (compare (dataOrderOf probe) (dataOrderOf target)) = _
  rw [fixed_key_data_order_empty recognized]
  cases probe with
  | ContractData row =>
    cases target <;> simp [MapLookup.fixedLedgerKey] at recognized <;> rfl
  | _ => cases MapLookup.compareLedgerKeyFields _ _ <;> rfl

private theorem compare_ledger_fixed_probe_for_data
    (fixed : MapLookup.fixedLedgerKey probe = true) :
    compareLedgerOrder (ledgerOrderKey probe)
      (ledgerOrderKey (.ContractData row)) =
        MapLookup.compareLedgerKeyFields probe (.ContractData row) := by
  cases probe <;> simp [MapLookup.fixedLedgerKey] at fixed <;> rfl

/-- All four enforcing ledger key variants share one order. The
comparator can stop at depth and budget checks before returning an order. -/
theorem ledger_comparison_success
    (targetDomain : CanonicalLedgerKey target) (probeDomain : CanonicalLedgerKey probe)
    (accepted : (compareLedger schedule depth remaining target probe meter).1 = .ok order) :
    order = compareLedgerOrder (ledgerOrderKey probe) (ledgerOrderKey target) := by
  cases targetDomain with
  | fixed fixed =>
    rw [compare_ledger_target_fixed fixed]
    apply MapLookup.fixed_ledger_comparison_success
    simpa [compareLedger, fixed] using accepted
  | data right b durB rightDecoded =>
    have ran : (compareOwnedData schedule depth remaining right (encodeKeyScVal b) durB probe meter).1 = .ok order := by
      cases right <;> exact accepted
    cases probeDomain with
    | fixed fixed =>
      unfold NativeStorageHas.Bridge.contractDataKey
      rw [compare_ledger_fixed_probe_for_data fixed]
      cases probe <;> simp [MapLookup.fixedLedgerKey] at fixed
      all_goals
        cases right
        all_goals exact (Except.ok.inj ran).symm
    | data left a durA leftDecoded =>
      let leftKey := NativeStorageHas.Bridge.contractDataKey left (encodeKeyScVal a) durA
      let rightKey := NativeStorageHas.Bridge.contractDataKey right (encodeKeyScVal b) durB
      change order = (MapLookup.compareLedgerKeyFields leftKey rightKey).then
        (compare (dataOrderOf leftKey) (dataOrderOf rightKey))
      have leftPayload := decoded_data_order (owner := left) (durability := durA) leftDecoded
      have rightPayload := decoded_data_order (owner := right) (durability := durB) rightDecoded
      change dataOrderOf leftKey = _ at leftPayload
      change dataOrderOf rightKey = _ at rightPayload
      rw [leftPayload, rightPayload]
      exact owned_data_key_order_success leftDecoded rightDecoded ran

/-- The order projection is injective on the keys admitted to the model. -/
theorem ledger_order_key_injective {probe target : LedgerKey}
    (targetDomain : CanonicalLedgerKey target) (probeDomain : CanonicalLedgerKey probe)
    (same : ledgerOrderKey probe = ledgerOrderKey target) : probe = target := by
  cases targetDomain with
  | fixed fixed => exact MapLookup.fixed_ledger_key_fields_injective fixed (congrArg Prod.fst same)
  | data right b durB rightDecoded =>
    cases probeDomain with
    | fixed fixed =>
      have payload := congrArg Prod.snd same
      simp only [ledgerOrderKey, fixed_key_data_order_empty fixed, decoded_data_order rightDecoded] at payload
      cases payload
    | data left a durA leftDecoded =>
      have payload := congrArg Prod.snd same
      simp only [ledgerOrderKey, decoded_data_order leftDecoded, decoded_data_order rightDecoded] at payload
      have values := Option.some.inj payload
      have owner := owner_order_key_injective (congrArg Prod.fst values)
      have key := key_scval_order_key_injective (congrArg (fun x : OwnedDataOrderKey => x.2.1) values)
      have rank : MapLookup.durabilityRank durA = MapLookup.durabilityRank durB :=
        congrArg (fun x : OwnedDataOrderKey => x.2.2) values
      have durability : durA = durB := by cases durA <;> cases durB <;> simp_all [MapLookup.durabilityRank]
      rw [owner, key, durability]

end ContractDataOrder

end NativeStorageHas.ScValCompare
