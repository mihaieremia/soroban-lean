import NativeStorageHas.StorageAdmission

namespace NativeStorageHas.StorageMutation

open Aeneas.Std (U32)
open SorobanLean.Host.Budget
open NativeStorageHas.Code.host.error (HostError)
open NativeStorageHas.Code.stellar_xdr.generated.ledger_key (LedgerKey)
open NativeStorageHas.Bridge (Entry internalError footprintError supported)
open StorageAdmission (KeyOrder Rows)

abbrev LedgerRows := Rows (Option Entry)

/-- The type flag projects the supported-ledger-entry check on decoded XDR.
The payload projects the decoded value and its caller-supplied TTL. -/
structure WriteValue where
  entry : Entry
  supportedType : Bool

structure MutationReceipt where
  result : Except HostError Unit
  rows : LedgerRows
  meter : Meter

/-- The native assignment happens after insert succeeds. A failure retains
the input rows, including after a charge during the map rebuild. -/
def commitInsert (schedule : Schedule) (compare : KeyOrder) (rows : LedgerRows)
    (key : LedgerKey) (value : Option Entry) (meter : Meter) : MutationReceipt :=
  match (StorageAdmission.insert schedule MapLookupMir.storageSize compare rows key value).run meter with
  | (.ok updated, charged) => ⟨.ok (), updated, charged⟩
  | (.error failure, charged) => ⟨.error failure, rows, charged⟩

private def putWritable (schedule : Schedule) (compare : KeyOrder) (rows : LedgerRows)
    (key : LedgerKey) (value : Option WriteValue) (meter : Meter) : MutationReceipt :=
  match value with
  | none => commitInsert schedule compare rows key none meter
  | some value =>
    match bulkCharge schedule meter KeyAllocationMir.kind KeyAllocationMir.iterations
        (some AdmissionMir.lazyEntrySize) with
    | (.error failure, charged) => ⟨.error (MapLookup.meterError failure), rows, charged⟩
    | (.ok (), charged) => commitInsert schedule compare rows key (some value.entry) charged

/-- Enforcing storage's put helper, before diagnostic decoration. A delete
inserts an absent slot. A write allocates the decoded lazy entry only after
the footprint permits it. -/
def put (schedule : Schedule) (compare : KeyOrder) (footprint : Rows Bool) (rows : LedgerRows)
    (key : LedgerKey) (value : Option WriteValue) (meter : Meter) : MutationReceipt :=
  if supported key && (value.all (·.supportedType)) then
    match MapLookup.getByKey schedule MapLookupMir.footprintSize footprint (compare key) meter with
    | (.error failure, checked) => ⟨.error failure, rows, checked⟩
    | (.ok (some true), checked) => putWritable schedule compare rows key value checked
    | (.ok _, checked) => ⟨.error footprintError, rows, checked⟩
  else ⟨.error internalError, rows, meter⟩

/-- Success of the enforcing put of a value entails a writable footprint,
lazy-entry allocation, and replacement at the ordered ledger position. -/
theorem put_value_success_replaces_ordered_row {compareKey : KeyOrder}
    (target : Nat) (inBounds : target < rows.size)
    (ordered : ∀ i (inBounds : i < rows.size) initial order,
      (compareKey key rows[i].1 initial).1 = .ok order → order = compare i target)
    (accepted : (put schedule compareKey footprint rows key (some value) meter).result = .ok ()) :
    (put schedule compareKey footprint rows key (some value) meter).rows =
      rows.setIfInBounds target (key, some value.entry) := by
  have supportedEntry : (supported key && (some value).all (·.supportedType)) = true := by
    by_contra rejected
    simp only [put, rejected, ite_false] at accepted
    contradiction
  simp only [put, supportedEntry, ite_true] at accepted ⊢
  split at accepted <;> try contradiction
  rename_i checked _
  simp only [putWritable] at accepted ⊢
  split at accepted <;> try contradiction
  simp only [commitInsert] at accepted ⊢
  split at accepted <;> try contradiction
  rename_i inserted _ ran
  exact StorageAdmission.insert_success_replaces_ordered_row schedule MapLookupMir.storageSize
    compareKey rows key (some value.entry) target inBounds ordered ran

theorem failed_put_preserves_rows {compareKey : KeyOrder}
    (rejected : (put schedule compareKey footprint rows key value meter).result = .error error) :
    (put schedule compareKey footprint rows key value meter).rows = rows := by
  by_cases supportedEntry : (supported key && value.all (·.supportedType)) = true
  · simp only [put, supportedEntry, ite_true] at rejected ⊢
    split at rejected
    · rfl
    · cases value with
      | none =>
        simp only [putWritable, commitInsert] at rejected ⊢
        split at rejected <;> first | contradiction | rfl
      | some value =>
        simp only [putWritable] at rejected ⊢
        split at rejected
        · rfl
        · simp only [commitInsert] at rejected ⊢
          split at rejected <;> first | contradiction | rfl
    · rfl
  · rw [put, ite_eq_right supportedEntry]

/-- A reached TTL application uses the entry and old TTL read by the
extension prelude. The row changes only to carry a strictly higher TTL. -/
def applyTtl (schedule : Schedule) (compare : KeyOrder) (rows : LedgerRows)
    (key : LedgerKey) (bytes : ByteArray) (oldLiveUntil newLiveUntil : U32)
    (meter : Meter) : MutationReceipt :=
  if oldLiveUntil.val < newLiveUntil.val then
    commitInsert schedule compare rows key (some (bytes, some newLiveUntil)) meter
  else ⟨.ok (), rows, meter⟩

structure TtlClock where
  sequence : U32
  maxEntryTtl : U32

def checkedDeadline (sequence : U32) (distance : Nat) : Option U32 :=
  let deadline := sequence.val + distance
  if deadline < 2^32 then some ⟨BitVec.ofNat 32 deadline⟩ else none

private def temporaryKey : LedgerKey → Bool
  | .ContractData entry =>
    match entry.durability with
    | .Temporary => true
    | .Persistent => false
  | _ => false

/-- Read the live lazy slot without decoding its payload. The footprint
check is read-only, including when the final step extends the TTL. -/
def readTtlSlot (schedule : Schedule) (compare : KeyOrder) (footprint : Rows Bool)
    (rows : LedgerRows) (key : LedgerKey) (meter : Meter) : Except HostError Entry × Meter :=
  match MapLookup.getByKey schedule MapLookupMir.footprintSize footprint (compare key) meter with
  | (.error failure, checked) => (.error failure, checked)
  | (.ok none, checked) => (.error footprintError, checked)
  | (.ok (some _), checked) =>
    match MapLookup.getByKey schedule MapLookupMir.storageSize rows (compare key) checked with
    | (.error failure, charged) => (.error failure, charged)
    | (.ok none, charged) => (.error internalError, charged)
    | (.ok (some none), charged) => (.error ⟨3, 3⟩, charged)
    | (.ok (some (some entry)), charged) => (.ok entry, charged)

/-- A successful TTL read returns the payload and deadline at the ordered
position of the requested ledger key. -/
theorem read_ttl_success_reads_ordered_row {compareKey : KeyOrder}
    (target : Nat) (inBounds : target < rows.size)
    (ordered : ∀ i (inBounds : i < rows.size) initial order,
      (compareKey key rows[i].1 initial).1 = .ok order → order = compare i target)
    (read : readTtlSlot schedule compareKey footprint rows key meter = (.ok entry, charged)) :
    rows[target].2 = some entry := by
  unfold readTtlSlot at read
  split at read
  · cases read
  · cases read
  · split at read
    · cases read
    · cases read
    · cases read
    · rename_i readRow
      cases read
      have result := MapLookup.keyed_success_reads_target schedule MapLookupMir.storageSize
        rows (compareKey key) _ target inBounds ordered (congrArg Prod.fst readRow)
      exact (Option.some.inj result).symm

private def extendLiveTtl (schedule : Schedule) (compare : KeyOrder) (rows : LedgerRows)
    (key : LedgerKey) (clock : TtlClock) (threshold extendTo : U32)
    (bytes : ByteArray) (oldLiveUntil : U32) (meter : Meter) : MutationReceipt :=
  if oldLiveUntil.val < clock.sequence.val then ⟨.error internalError, rows, meter⟩
  else
    match checkedDeadline clock.sequence (clock.maxEntryTtl.val - 1) with
    | none => ⟨.error ⟨2, 7⟩, rows, meter⟩
    | some maximum =>
      if !StorageAdmission.hasDurability key then ⟨.error internalError, rows, meter⟩
      else if temporaryKey key && decide (maximum.val - clock.sequence.val < extendTo.val) then
        ⟨.error ⟨3, 6⟩, rows, meter⟩
      else
        match checkedDeadline clock.sequence extendTo.val with
        | none => ⟨.error ⟨2, 7⟩, rows, meter⟩
        | some candidate =>
          if oldLiveUntil.val - clock.sequence.val ≤ threshold.val then
            let deadline := if maximum.val < candidate.val then maximum else candidate
            applyTtl schedule compare rows key bytes oldLiveUntil deadline meter
          else ⟨.ok (), rows, meter⟩

/-- The legacy durable TTL extension, starting after key construction
and a successful storage and ledger-info borrow. Error payloads precede
diagnostic decoration. Checked arithmetic precedes the threshold test. -/
def extendTtl (schedule : Schedule) (compare : KeyOrder) (footprint : Rows Bool)
    (rows : LedgerRows) (key : LedgerKey) (clock : TtlClock) (threshold extendTo : U32)
    (meter : Meter) : MutationReceipt :=
  if extendTo.val < threshold.val then ⟨.error ⟨3, 2⟩, rows, meter⟩
  else if supported key then
    match readTtlSlot schedule compare footprint rows key meter with
    | (.error failure, charged) => ⟨.error failure, rows, charged⟩
    | (.ok (_, none), charged) => ⟨.error internalError, rows, charged⟩
    | (.ok (bytes, some previous), charged) =>
      extendLiveTtl schedule compare rows key clock threshold extendTo bytes previous charged
  else ⟨.error internalError, rows, meter⟩

theorem ttl_invalid_threshold_precedes_reads {compare : KeyOrder}
    (invalid : extendTo.val < threshold.val) :
    extendTtl schedule compare footprint rows key clock threshold extendTo meter =
      ⟨.error ⟨3, 2⟩, rows, meter⟩ := by
  simp [extendTtl, invalid]

theorem ttl_read_failure_preserves_rows {compare : KeyOrder}
    (valid : threshold.val ≤ extendTo.val) (admitted : supported key = true)
    (failed : readTtlSlot schedule compare footprint rows key meter = (.error error, charged)) :
    extendTtl schedule compare footprint rows key clock threshold extendTo meter =
      ⟨.error error, rows, charged⟩ := by
  simp [extendTtl, Nat.not_lt_of_ge valid, admitted, failed]

theorem ttl_expired_precedes_deadline_calculation {compare : KeyOrder}
    (valid : threshold.val ≤ extendTo.val) (admitted : supported key = true)
    (read : readTtlSlot schedule compare footprint rows key meter = (.ok (bytes, some old), charged))
    (expired : old.val < clock.sequence.val) :
    extendTtl schedule compare footprint rows key clock threshold extendTo meter =
      ⟨.error internalError, rows, charged⟩ := by
  simp [extendTtl, Nat.not_lt_of_ge valid, admitted, read, extendLiveTtl, expired]

/-- Once a persistent row has been read and both deadline checks fit, the
legacy import applies the clamped candidate if the threshold is reached.
The low-level apply charges an insertion only if the deadline increases. -/
theorem persistent_ttl_after_live_read {compare : KeyOrder}
    (valid : threshold.val ≤ extendTo.val)
    (read : readTtlSlot schedule compare footprint rows (.ContractData ⟨contract, raw, .Persistent⟩) meter =
      (.ok (bytes, some old), charged))
    (live : clock.sequence.val ≤ old.val)
    (maxFits : checkedDeadline clock.sequence (clock.maxEntryTtl.val - 1) = some maximum)
    (candidateFits : checkedDeadline clock.sequence extendTo.val = some candidate) :
    let key := LedgerKey.ContractData ⟨contract, raw, .Persistent⟩
    extendTtl schedule compare footprint rows key clock threshold extendTo meter =
      if old.val - clock.sequence.val ≤ threshold.val then
        applyTtl schedule compare rows key bytes old (if maximum.val < candidate.val then maximum else candidate)
          charged
      else ⟨.ok (), rows, charged⟩ := by
  simp [extendTtl, Nat.not_lt_of_ge valid, supported, read, extendLiveTtl, Nat.not_lt_of_ge live,
    maxFits, StorageAdmission.hasDurability, temporaryKey, candidateFits]

/-- Every successful persistent renewal has already read a live TTL and
checked both deadlines, even when it did not enter the update branch. -/
theorem persistent_ttl_success_reads_and_checks {compare : KeyOrder}
    (valid : threshold.val ≤ extendTo.val)
    (accepted : (extendTtl schedule compare footprint rows (.ContractData ⟨contract, raw, .Persistent⟩)
      clock threshold extendTo meter).result = .ok ()) :
    ∃ bytes old charged maximum candidate,
      readTtlSlot schedule compare footprint rows (.ContractData ⟨contract, raw, .Persistent⟩) meter =
        (.ok (bytes, some old), charged) ∧
      clock.sequence.val ≤ old.val ∧
      checkedDeadline clock.sequence (clock.maxEntryTtl.val - 1) = some maximum ∧
      checkedDeadline clock.sequence extendTo.val = some candidate := by
  unfold extendTtl at accepted
  simp only [Nat.not_lt_of_ge valid, ite_false, supported, ite_true]
    at accepted
  split at accepted
  · contradiction
  · contradiction
  · rename_i bytes old charged read
    by_cases expired : old.val < clock.sequence.val
    · simp [extendLiveTtl, expired] at accepted
    · cases maxFits : checkedDeadline clock.sequence (clock.maxEntryTtl.val - 1) with
      | none => simp [extendLiveTtl, expired, maxFits] at accepted
      | some maximum =>
        cases candidateFits : checkedDeadline clock.sequence extendTo.val with
        | none =>
          simp [extendLiveTtl, expired, maxFits, StorageAdmission.hasDurability, temporaryKey,
            candidateFits] at accepted
        | some candidate =>
          exact ⟨bytes, old, charged, maximum, candidate, read, Nat.le_of_not_gt expired, rfl, rfl⟩

theorem checked_deadline_value {sequence deadline : U32} {distance : Nat}
    (checked : checkedDeadline sequence distance = some deadline) :
    deadline.val = sequence.val + distance := by
  unfold checkedDeadline at checked
  dsimp only at checked
  split at checked
  · rename_i fits
    cases checked
    change (sequence.val + distance) % 2^32 = sequence.val + distance
    exact Nat.mod_eq_of_lt fits
  · contradiction

theorem persistent_ttl_clamps_and_reuses_read_payload {compare : KeyOrder}
    (valid : threshold.val ≤ extendTo.val)
    (read : readTtlSlot schedule compare footprint rows (.ContractData ⟨contract, raw, .Persistent⟩) meter =
      (.ok (bytes, some old), charged))
    (live : clock.sequence.val ≤ old.val)
    (maxFits : checkedDeadline clock.sequence (clock.maxEntryTtl.val - 1) = some maximum)
    (candidateFits : checkedDeadline clock.sequence extendTo.val = some candidate)
    (reached : old.val - clock.sequence.val ≤ threshold.val)
    (clamped : maximum.val < candidate.val) :
    let key := LedgerKey.ContractData ⟨contract, raw, .Persistent⟩
    extendTtl schedule compare footprint rows key clock threshold extendTo meter =
      applyTtl schedule compare rows key bytes old maximum charged := by
  simp [persistent_ttl_after_live_read valid read live maxFits candidateFits, reached, clamped]

theorem persistent_ttl_overflow_precedes_threshold {compare : KeyOrder}
    (valid : threshold.val ≤ extendTo.val)
    (read : readTtlSlot schedule compare footprint rows (.ContractData ⟨contract, raw, .Persistent⟩) meter =
      (.ok (bytes, some old), charged))
    (live : clock.sequence.val ≤ old.val)
    (maxFits : checkedDeadline clock.sequence (clock.maxEntryTtl.val - 1) = some maximum)
    (overflows : 2^32 ≤ clock.sequence.val + extendTo.val) :
    extendTtl schedule compare footprint rows (.ContractData ⟨contract, raw, .Persistent⟩)
      clock threshold extendTo meter = ⟨.error ⟨2, 7⟩, rows, charged⟩ := by
  have candidate : checkedDeadline clock.sequence extendTo.val = none := by
    simpa [checkedDeadline] using overflows
  simp [extendTtl, Nat.not_lt_of_ge valid, supported, read, extendLiveTtl, Nat.not_lt_of_ge live,
    maxFits, StorageAdmission.hasDurability, temporaryKey, candidate]

theorem failed_insert_preserves_rows
    {compare : KeyOrder}
    (failed : (StorageAdmission.insert schedule MapLookupMir.storageSize compare rows key value).run meter =
      (.error error, charged)) :
    commitInsert schedule compare rows key value meter = ⟨.error error, rows, charged⟩ := by
  simp [commitInsert, failed]

theorem put_denial_precedes_allocation
    {compare : KeyOrder}
    (admitted : (supported key && value.all (·.supportedType)) = true)
    (denied : MapLookup.getByKey schedule MapLookupMir.footprintSize footprint (compare key) meter =
      (.ok slot, checked))
    (notWritable : slot ≠ some true) :
    put schedule compare footprint rows key value meter = ⟨.error footprintError, rows, checked⟩ := by
  cases slot with
  | none => simp [put, admitted, denied]
  | some access => cases access <;> simp_all [put]

theorem put_allocation_failure_precedes_insert
    {compare : KeyOrder} {failure : MeterError}
    (admitted : (supported key && value.supportedType) = true)
    (writable : MapLookup.getByKey schedule MapLookupMir.footprintSize footprint (compare key) meter =
      (.ok (some true), checked))
    (failed : bulkCharge schedule checked KeyAllocationMir.kind KeyAllocationMir.iterations
      (some AdmissionMir.lazyEntrySize) = (.error failure, charged)) :
    put schedule compare footprint rows key (some value) meter =
      ⟨.error (MapLookup.meterError failure), rows, charged⟩ := by
  simp [put, admitted, writable, putWritable, failed]

theorem ttl_application_never_shortens
    {compare : KeyOrder}
    (noIncrease : newLiveUntil.val ≤ oldLiveUntil.val) :
    applyTtl schedule compare rows key bytes oldLiveUntil newLiveUntil meter = ⟨.ok (), rows, meter⟩ := by
  simp [applyTtl, Nat.not_lt_of_ge noIncrease]

end NativeStorageHas.StorageMutation
