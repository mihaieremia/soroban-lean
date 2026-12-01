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

/-- A reached TTL application uses the entry and old TTL read by the
extension prelude. The row changes only to carry a strictly higher TTL. -/
def applyTtl (schedule : Schedule) (compare : KeyOrder) (rows : LedgerRows)
    (key : LedgerKey) (bytes : ByteArray) (oldLiveUntil newLiveUntil : U32)
    (meter : Meter) : MutationReceipt :=
  if oldLiveUntil.val < newLiveUntil.val then
    commitInsert schedule compare rows key (some (bytes, some newLiveUntil)) meter
  else ⟨.ok (), rows, meter⟩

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
