import NativeStorageHas.KeyAllocationMir
import NativeStorageHas.MapLookupMir
import NativeStorageHas.Bridge
import SorobanLean.Host.VectorModel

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

open SorobanLean.Host

abbrev KeyComparison (Key : Type) := Key → Meter → Except HostError Ordering × Meter

structure SearchReceipt where
  result : Except HostError VectorModel.SearchResult
  meter : Meter
  visited : List Nat

private def recordProbe (index : Nat) (receipt : SearchReceipt) : SearchReceipt :=
  { receipt with visited := index :: receipt.visited }

/-- The reviewed pre-1.82 search visits the midpoint of the current
half-open range. The find wrapper records a comparison error and presents
equality to Rust's search, so its first comparison error is terminal. -/
def searchRange (compare : KeyComparison Key) (values : Array Key)
    (base size : Nat) (bound : base + size ≤ values.size) (meter : Meter) : SearchReceipt :=
  if positive : 0 < size then
    let mid := base + size / 2
    have inBounds : mid < values.size := by omega
    let (result, compared) := compare values[mid] meter
    recordProbe mid (match result with
      | .error error => ⟨.error error, compared, []⟩
      | .ok .eq => ⟨.ok (.found mid), compared, []⟩
      | .ok .lt => searchRange compare values (mid + 1) (size - (size / 2 + 1)) (by omega) compared
      | .ok .gt => searchRange compare values base (size / 2) (by omega) compared)
  else ⟨.ok (.missing base), meter, []⟩
termination_by size
decreasing_by all_goals omega

def search (compare : KeyComparison Key) (values : Array Key) (meter : Meter) : SearchReceipt :=
  searchRange compare values 0 values.size (by simp) meter

/-- At every reached range, a failed midpoint comparison returns its meter
and error without making another comparison. -/
theorem midpoint_error_stops_search {compare : KeyComparison Key} {values : Array Key}
    {base size : Nat} {bound : base + size ≤ values.size} {meter : Meter}
    (positive : 0 < size) {error : HostError} {compared : Meter}
    (failed : compare (getElem values (base + size / 2) (by omega)) meter = (.error error, compared)) :
    searchRange compare values base size bound meter =
      ⟨.error error, compared, [base + size / 2]⟩ := by
  rw [searchRange]
  simp [positive, failed, recordProbe]

/-- Every visited index stays inside the active range and the original array. -/
theorem search_visits_in_range (compare : KeyComparison Key) (values : Array Key)
    (base size : Nat) (bound : base + size ≤ values.size) (meter : Meter) :
    ∀ index ∈ (searchRange compare values base size bound meter).visited,
      base ≤ index ∧ index < base + size := by
  rw [searchRange]
  by_cases positive : 0 < size
  · rw [dite_eq_left positive]
    dsimp only
    generalize compare (getElem values (base + size / 2) (by omega)) meter = checked
    cases checked with
    | mk outcome compared =>
      cases outcome with
      | error error =>
        simp only [recordProbe, List.mem_singleton]
        intro index same
        subst index
        omega
      | ok order =>
        cases order with
        | eq =>
          simp only [recordProbe, List.mem_singleton]
          intro index same
          subst index
          omega
        | lt =>
          intro index seen
          simp only [recordProbe, List.mem_cons] at seen
          rcases seen with rfl | seen
          · omega
          obtain ⟨low, high⟩ := search_visits_in_range compare values
            (base + size / 2 + 1) (size - (size / 2 + 1)) (by omega) compared index seen
          omega
        | gt =>
          intro index seen
          simp only [recordProbe, List.mem_cons] at seen
          rcases seen with rfl | seen
          · omega
          obtain ⟨low, high⟩ := search_visits_in_range compare values base
            (size / 2) (by omega) compared index seen
          omega
  · simp [positive]
termination_by size
decreasing_by all_goals omega

/-- Erasing meter effects agrees with Soroban Lean's existing search for
comparisons whose result is independent of the meter. -/
theorem search_matches_pure (compare : KeyComparison Key) (pureCompare : Key → Except HostError Ordering)
    (agrees : ∀ value meter, (compare value meter).1 = pureCompare value)
    (values : Array Key) (base size : Nat) (bound : base + size ≤ values.size) (meter : Meter) :
    (searchRange compare values base size bound meter).result =
      VectorModel.binarySearchRange pureCompare values base size bound := by
  rw [searchRange, VectorModel.binarySearchRange]
  by_cases positive : 0 < size
  · simp only [dite_eq_left positive]
    let mid := base + size / 2
    have fits : mid < values.size := by dsimp [mid]; omega
    cases checked : compare values[mid] meter with
    | mk result compared =>
      change (compare (getElem values (base + size / 2) (by omega)) meter) = (result, compared) at checked
      have same := agrees values[mid] meter
      rw [checked] at same
      dsimp only at same
      rw [← same]
      cases result with
      | error error => rfl
      | ok order =>
        cases order with
        | eq => rfl
        | lt =>
          exact search_matches_pure compare pureCompare agrees values
            (base + size / 2 + 1) (size - (size / 2 + 1)) (by omega) compared
        | gt =>
          exact search_matches_pure compare pureCompare agrees values base (size / 2) (by omega) compared
  · simp [positive]
termination_by size
decreasing_by all_goals omega

/-- The metered lookup derives the search report from its actual key array.
A callback supplies only one key comparison and its own meter effects. -/
def getByKey (schedule : Schedule) (entrySize : UInt64) (rows : Array (Key × α))
    (compare : KeyComparison Key) (meter : Meter) : Except HostError (Option α) × Meter :=
  get schedule entrySize (rows.map Prod.snd) (fun initial =>
    let receipt := search compare (rows.map Prod.fst) initial
    (receipt.result.map (fun result => match result with
      | .found index => some index
      | .missing _ => none), receipt.meter)) meter

theorem keyed_search_error_skips_comparison {schedule entrySize} {rows : Array (Key × α)}
    {compare meter failure charged}
    (failed : searchCharge schedule meter entrySize rows.size = (.error failure, charged)) :
    getByKey schedule entrySize rows compare meter = (.error (meterError failure), charged) := by
  simp [getByKey, get, failed]


theorem keyed_comparison_error_skips_hit {schedule entrySize} {rows : Array (Key × α)}
    {compare meter charged error}
    (paid : searchCharge schedule meter entrySize rows.size = (.ok (), charged))
    (failed : (search compare (rows.map Prod.fst) charged).result = .error error) :
    getByKey schedule entrySize rows compare meter =
      (.error error, (search compare (rows.map Prod.fst) charged).meter) := by
  simp [getByKey, get, paid, failed, Except.map]

end NativeStorageHas.MapLookup
