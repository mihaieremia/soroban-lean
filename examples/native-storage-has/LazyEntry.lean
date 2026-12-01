import NativeStorageHas.LazyEntryMir
import NativeStorageHas.StorageMutation

namespace NativeStorageHas.LazyEntry

open SorobanLean.Host.Budget
open NativeStorageHas.Code.host.error (HostError)
open NativeStorageHas.Bridge (internalError)

/-- A separately held lazy ledger row. A successful decode memoizes the
value while keeping the original encoded bytes. -/
structure State (α : Type) where
  encoded : Option ByteArray
  cached : Option α

structure Receipt (α : Type) where
  result : Except HostError α
  state : State α
  meter : Meter

def decodeCharge (schedule : Schedule) (bytes : ByteArray) (meter : Meter) :
    Except MeterError Unit × Meter :=
  bulkCharge schedule meter LazyEntryMir.deserKind KeyAllocationMir.iterations
    (some (UInt64.ofNat bytes.size))

def entryAllocation (schedule : Schedule) (meter : Meter) : Except MeterError Unit × Meter :=
  bulkCharge schedule meter KeyAllocationMir.kind KeyAllocationMir.iterations (some LazyEntryMir.entrySize)

/-- The native LazyLedgerEntry::decoded order. The decoder represents
LedgerEntry::from_xdr under the input buffer and native XDR depth limits. -/
def decode (schedule : Schedule) (decodeXdr : ByteArray → Except HostError α)
    (entry : State α) (meter : Meter) : Receipt α :=
  match entry.cached with
  | some value => ⟨.ok value, entry, meter⟩
  | none => match entry.encoded with
    | none => ⟨.error internalError, entry, meter⟩
    | some bytes => match decodeCharge schedule bytes meter with
      | (.error failure, charged) => ⟨.error (MapLookup.meterError failure), entry, charged⟩
      | (.ok (), charged) => match decodeXdr bytes with
        | .error error => ⟨.error error, entry, charged⟩
        | .ok value => match entryAllocation schedule charged with
          | (.error failure, allocated) => ⟨.error (MapLookup.meterError failure), entry, allocated⟩
          | (.ok (), allocated) => ⟨.ok value, {entry with cached := some value}, allocated⟩

/-- The full-entry read verifies the key only on the first decode. The
callback includes building and comparing the ledger key with its meter. -/
def read (schedule : Schedule) (decodeXdr : ByteArray → Except HostError α)
    (verifyKey : α → Meter → Except HostError Bool × Meter)
    (entry : State α) (meter : Meter) : Receipt α :=
  let decoded := decode schedule decodeXdr entry meter
  match decoded.result with
  | .error _ => decoded
  | .ok value =>
    if entry.cached.isSome then decoded
    else
      match verifyKey value decoded.meter with
      | (.error error, checked) => {decoded with result := .error error, meter := checked}
      | (.ok false, checked) => {decoded with result := .error internalError, meter := checked}
      | (.ok true, checked) => {decoded with meter := checked}

theorem cached_read_skips_decode_and_key_check
    (cached : entry.cached = some value) :
    read schedule decodeXdr verifyKey entry meter = ⟨.ok value, entry, meter⟩ := by
  simp [read, decode, cached]

theorem deser_failure_precedes_decode_allocation_and_key_check
    {failure : MeterError}
    (cached : entry.cached = none) (encoded : entry.encoded = some bytes)
    (failed : decodeCharge schedule bytes meter = (.error failure, charged)) :
    read schedule decodeXdr verifyKey entry meter =
      ⟨.error (MapLookup.meterError failure), entry, charged⟩ := by
  simp [read, decode, cached, encoded, failed]

theorem invalid_xdr_precedes_allocation_and_key_check
    (cached : entry.cached = none) (encoded : entry.encoded = some bytes)
    (paid : decodeCharge schedule bytes meter = (.ok (), charged))
    (invalid : decodeXdr bytes = .error error) :
    read schedule decodeXdr verifyKey entry meter = ⟨.error error, entry, charged⟩ := by
  simp [read, decode, cached, encoded, paid, invalid]

theorem allocation_failure_keeps_uncached_entry
    {failure : MeterError}
    (cached : entry.cached = none) (encoded : entry.encoded = some bytes)
    (paid : decodeCharge schedule bytes meter = (.ok (), charged))
    (valid : decodeXdr bytes = .ok value)
    (failed : entryAllocation schedule charged = (.error failure, allocated)) :
    read schedule decodeXdr verifyKey entry meter =
      ⟨.error (MapLookup.meterError failure), entry, allocated⟩ := by
  simp [read, decode, cached, encoded, paid, valid, failed]

theorem fresh_key_mismatch_follows_memoization
    (cached : entry.cached = none) (encoded : entry.encoded = some bytes)
    (paid : decodeCharge schedule bytes meter = (.ok (), charged))
    (valid : decodeXdr bytes = .ok value)
    (allocation : entryAllocation schedule charged = (.ok (), allocated))
    (mismatch : verifyKey value allocated = (.ok false, checked)) :
    read schedule decodeXdr verifyKey entry meter =
      ⟨.error internalError, {entry with cached := some value}, checked⟩ := by
  simp [read, decode, cached, encoded, paid, valid, allocation, mismatch]

theorem fresh_key_success_memoizes
    (cached : entry.cached = none) (encoded : entry.encoded = some bytes)
    (paid : decodeCharge schedule bytes meter = (.ok (), charged))
    (valid : decodeXdr bytes = .ok value)
    (allocation : entryAllocation schedule charged = (.ok (), allocated))
    (verified : verifyKey value allocated = (.ok true, checked)) :
    read schedule decodeXdr verifyKey entry meter =
      ⟨.ok value, {entry with cached := some value}, checked⟩ := by
  simp [read, decode, cached, encoded, paid, valid, allocation, verified]

end NativeStorageHas.LazyEntry
