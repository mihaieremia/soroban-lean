import NativeStorageHas.KeyAllocationMir
import NativeStorageHas.MapLookupMir
import NativeStorageHas.Bridge

namespace NativeStorageHas.MapLookup

open SorobanLean.Host.Budget
open NativeStorageHas.Code.host.error (HostError)

abbrev Comparison := Meter → Except HostError (Option Nat) × Meter

def meterError : MeterError → HostError
  | .internalError => ⟨7, 7⟩
  | .exceededLimit => ⟨7, 5⟩

def searchCharge (schedule : Schedule) (meter : Meter) (entrySize : UInt64) (length : Nat) :
    Except MeterError Unit × Meter :=
  bulkCharge schedule meter MapLookupMir.kind KeyAllocationMir.iterations
    (MapLookupMir.searchInput entrySize (UInt64.ofNat length))

def hitCharge (schedule : Schedule) (meter : Meter) (entrySize : UInt64) :
    Except MeterError Unit × Meter :=
  bulkCharge schedule meter MapLookupMir.kind KeyAllocationMir.iterations
    (some (satMul entrySize MapLookupMir.accessCount))

/-- The reviewed map lookup charges for the search before comparing keys.
A hit pays for the entry access before the array read. The comparison
callback provides the native search result and comparison meter effects. -/
def get (schedule : Schedule) (entrySize : UInt64) (values : Array α)
    (compare : Comparison) (meter : Meter) : Except HostError (Option α) × Meter :=
  match searchCharge schedule meter entrySize values.size with
  | (.error failure, charged) => (.error (meterError failure), charged)
  | (.ok (), charged) =>
    match compare charged with
    | (.error trap, compared) => (.error trap, compared)
    | (.ok none, compared) => (.ok none, compared)
    | (.ok (some index), compared) =>
      match hitCharge schedule compared entrySize with
      | (.error failure, read) => (.error (meterError failure), read)
      | (.ok (), read) =>
        match values[index]? with
        | some value => (.ok (some value), read)
        | none => (.error (⟨4, 7⟩), read)

theorem search_error_skips_comparison {schedule entrySize} {values : Array α} {compare meter failure charged}
    (failed : searchCharge schedule meter entrySize values.size = (.error failure, charged)) :
    get schedule entrySize values compare meter = (.error (meterError failure), charged) := by
  simp [get, failed]

theorem comparison_result_skips_hit {schedule entrySize} {values : Array α} {compare meter charged}
    (paid : searchCharge schedule meter entrySize values.size = (.ok (), charged)) :
    (∀ trap compared, compare charged = (.error trap, compared) →
      get schedule entrySize values compare meter = (.error trap, compared)) ∧
    (∀ compared, compare charged = (.ok none, compared) →
      get schedule entrySize values compare meter = (.ok none, compared)) := by
  constructor <;> intros <;> simp [get, *]

theorem hit_error_precedes_entry_read {schedule entrySize} {values : Array α}
    {compare meter charged index compared failure read}
    (paid : searchCharge schedule meter entrySize values.size = (.ok (), charged))
    (found : compare charged = (.ok (some index), compared))
    (failed : hitCharge schedule compared entrySize = (.error failure, read)) :
    get schedule entrySize values compare meter = (.error (meterError failure), read) := by
  simp [get, paid, found, failed]

end NativeStorageHas.MapLookup
