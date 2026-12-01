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
open NativeStorageHas.Code.stellar_xdr.generated.ledger_key (LedgerKey)
open NativeStorageHas.Code.stellar_xdr.generated.sc_address (ScAddress)
open NativeStorageHas.Code.stellar_xdr.generated.contract_data_durability (ContractDataDurability)
open NativeStorageHas.Code.stellar_xdr.generated.ledger_key_contract_data (LedgerKeyContractData)

abbrev KeyComparison (Key : Type) := Key → Meter → Except HostError Ordering × Meter

abbrev ContractId := Aeneas.Std.Array Aeneas.Std.U8 32#usize
abbrev ScValComparison := ByteArray → KeyComparison ByteArray

def fixedCompareCharge (schedule : Schedule) (meter : Meter) (size : UInt64) :
    Except MeterError Unit × Meter :=
  bulkCharge schedule meter MapLookupMir.compareKind KeyAllocationMir.iterations (some size)

private def chargeCompare (schedule : Schedule) (size : UInt64) (order : Unit → Ordering) :
    Meter → Except HostError Ordering × Meter := fun meter =>
  match fixedCompareCharge schedule meter size with
  | (.error failure, charged) => (.error (meterError failure), charged)
  | (.ok (), charged) => (.ok (order ()), charged)

/-- Rust derives address ordering from the XDR variant and, for two
contract addresses, the unsigned bytes of the contract ID. -/
def addressAgainstContract (probe : ScAddress) (target : ContractId) : Ordering :=
  match probe with
  | .Account _ => .lt
  | .Contract id => List.compareLex (fun a b : Aeneas.Std.U8 => compare a.val b.val) id.val target.val
  | .MuxedAccount _ | .ClaimableBalance _ | .LiquidityPool _ => .gt

private def durabilityOrder : ContractDataDurability → ContractDataDurability → Ordering
  | .Temporary, .Persistent => .lt
  | .Persistent, .Temporary => .gt
  | _, _ => .eq

def addressCharge (schedule : Schedule) (probe : LedgerKeyContractData) (target : ContractId) :
    Meter → Except HostError Ordering × Meter :=
  chargeCompare schedule MapLookupMir.addressSize fun _ => addressAgainstContract probe.contract target

private def thenIfEqual (current : Except HostError Ordering × Meter)
    (next : Meter → Except HostError Ordering × Meter) : Except HostError Ordering × Meter :=
  match current with
  | (.ok .eq, charged) => next charged
  | _ => current

/-- The native comparator first admits the probe's ledger key type. The
query is a supported ContractData key. Equal ContractData variants compare
address, ScVal, and durability in order. -/
def compareContractDataWithAddress (schedule : Schedule) (compareScVal : ScValComparison)
    (compareOwner : LedgerKeyContractData → Meter → Except HostError Ordering × Meter)
    (key : ByteArray) (durability : ContractDataDurability) : KeyComparison LedgerKey := fun probe meter =>
  match probe with
  | .Account _ | .Trustline _ => (.ok .lt, meter)
  | .ContractCode _ => (.ok .gt, meter)
  | .ContractData data =>
    thenIfEqual (compareOwner data meter) fun addressed =>
      thenIfEqual (compareScVal data.key key addressed) fun compared =>
        chargeCompare schedule MapLookupMir.durabilitySize
          (fun _ => durabilityOrder data.durability durability) compared
  | _ => (.error Bridge.internalError, meter)

def compareContractData (schedule : Schedule) (compareScVal : ScValComparison)
    (target : ContractId) (key : ByteArray) (durability : ContractDataDurability) : KeyComparison LedgerKey :=
  compareContractDataWithAddress schedule compareScVal (fun probe => addressCharge schedule probe target)
    key durability

open NativeStorageHas.Code.stellar_xdr.generated.account_id (AccountId)

/-- Classic account addresses precede the other address variants. A pair
compares its Ed25519 public keys as unsigned bytes. -/
def addressAgainstAccount (probe : ScAddress) (target : AccountId) : Ordering :=
  match probe, target with
  | .Account (.PublicKeyTypeEd25519 candidate), .PublicKeyTypeEd25519 publicKey =>
    List.compareLex (fun a b : Aeneas.Std.U8 => compare a.val b.val) candidate.val publicKey.val
  | _, _ => .gt

def accountAddressCharge (schedule : Schedule) (probe : LedgerKeyContractData) (target : AccountId) :
    Meter → Except HostError Ordering × Meter :=
  chargeCompare schedule MapLookupMir.addressSize fun _ => addressAgainstAccount probe.contract target

def compareAccountData (schedule : Schedule) (compareScVal : ScValComparison)
    (target : AccountId) (key : ByteArray) (durability : ContractDataDurability) : KeyComparison LedgerKey :=
  compareContractDataWithAddress schedule compareScVal (fun probe => accountAddressCharge schedule probe target)
    key durability

/-- Persistent data follows temporary data in the ledger-key tuple. -/
def durabilityRank : ContractDataDurability → Nat
  | .Temporary => 0
  | .Persistent => 1

private theorem fixed_compare_result {result : Ordering}
    (accepted : (chargeCompare schedule size (fun _ => expected) meter).1 = .ok result) :
    result = expected := by
  unfold chargeCompare at accepted
  split at accepted
  · simp at accepted
  · exact (Except.ok.inj accepted).symm

open NativeStorageHas.Code.stellar_xdr.generated.trust_line_asset (TrustLineAsset)

def keyBytes (bytes : Aeneas.Std.Array Aeneas.Std.U8 size) : List Nat :=
  bytes.val.map (·.val)

theorem key_bytes_injective {a b : Aeneas.Std.Array Aeneas.Std.U8 size}
    (same : keyBytes a = keyBytes b) : a = b := by
  apply Aeneas.Std.Array.ext
  exact (List.map_inj_right (fun _ _ => Aeneas.Std.UScalar.eq_of_val_eq)).mp same

def publicKeyBytes : AccountId → List Nat
  | .PublicKeyTypeEd25519 bytes => keyBytes bytes

theorem public_key_bytes_injective {a b : AccountId}
    (same : publicKeyBytes a = publicKeyBytes b) : a = b := by
  cases a
  cases b
  exact congrArg _ (key_bytes_injective same)

private abbrev AssetFields := Nat × List Nat × List Nat

private def trustlineAssetFields : TrustLineAsset → AssetFields
  | .Native => (0, [], [])
  | .CreditAlphanum4 asset => (1, keyBytes asset.asset_code, publicKeyBytes asset.issuer)
  | .CreditAlphanum12 asset => (2, keyBytes asset.asset_code, publicKeyBytes asset.issuer)
  | .PoolShare id => (3, keyBytes id, [])

private theorem trustline_asset_fields_injective {a b : TrustLineAsset}
    (same : trustlineAssetFields a = trustlineAssetFields b) : a = b := by
  have tag := congrArg Prod.fst same
  cases a <;> cases b <;> simp [trustlineAssetFields] at tag
  · rfl
  all_goals
    first
    | exact congrArg TrustLineAsset.PoolShare (key_bytes_injective (congrArg (fun x : AssetFields => x.2.1) same))
    | rename_i left right
      rcases left with ⟨leftCode, leftIssuer⟩
      rcases right with ⟨rightCode, rightIssuer⟩
      have code : leftCode = rightCode :=
        key_bytes_injective (congrArg (fun x : AssetFields => x.2.1) same)
      have issuer : leftIssuer = rightIssuer :=
        public_key_bytes_injective (congrArg (fun x : AssetFields => x.2.2) same)
      subst rightCode rightIssuer
      rfl

/-- The order on fixed-size XDR ledger keys and the discriminant of a
contract-data key. The data fields have their own metered comparator. -/
abbrev LedgerKeyFields := Nat × List Nat × AssetFields

def ledgerKeyFields : LedgerKey → LedgerKeyFields
  | .Account row => (0, publicKeyBytes row.account_id, (0, [], []))
  | .Trustline row => (1, publicKeyBytes row.account_id, trustlineAssetFields row.asset)
  | .ContractData _ => (6, [], (0, [], []))
  | .ContractCode row => (7, keyBytes row.hash, (0, [], []))
  | _ => (10, [], (0, [], []))

def fixedLedgerKey : LedgerKey → Bool
  | .Account _ | .Trustline _ | .ContractCode _ => true
  | _ => false

section FixedLedgerCompare

attribute [local instance] lexOrd

def compareLedgerKeyFields (probe target : LedgerKey) : Ordering :=
  compare (ledgerKeyFields probe) (ledgerKeyFields target)

def fixedLedgerComparisonSize : LedgerKey → LedgerKey → Option UInt64
  | .Account _, .Account _ => some MapLookupMir.sizeLedgerKeyAccount
  | .Trustline _, .Trustline _ => some MapLookupMir.sizeLedgerKeyTrustLine
  | .ContractCode _, .ContractCode _ => some MapLookupMir.sizeLedgerKeyContractCode
  | _, _ => none

/-- The native fixed-record branches charge the declared size once.
Different supported variants compare their discriminants without a charge. -/
def compareFixedLedgerKey (schedule : Schedule) (target : LedgerKey) : KeyComparison LedgerKey := fun probe meter =>
  if Bridge.supported probe && fixedLedgerKey target then
    match fixedLedgerComparisonSize probe target with
    | none => (.ok (compareLedgerKeyFields probe target), meter)
    | some size => chargeCompare schedule size (fun _ => compareLedgerKeyFields probe target) meter
  else (.error Bridge.internalError, meter)

theorem fixed_ledger_comparison_charges_declared_size
    (probeSupported : Bridge.supported probe = true) (targetFixed : fixedLedgerKey target = true)
    (input : fixedLedgerComparisonSize probe target = some size) :
    compareFixedLedgerKey schedule target probe meter =
      (match fixedCompareCharge schedule meter size with
       | (.error failure, charged) => (.error (meterError failure), charged)
       | (.ok (), charged) => (.ok (compareLedgerKeyFields probe target), charged)) := by
  simp [compareFixedLedgerKey, probeSupported, targetFixed, input, chargeCompare]

theorem fixed_ledger_comparison_cross_variant_is_free
    (probeSupported : Bridge.supported probe = true) (targetFixed : fixedLedgerKey target = true)
    (different : fixedLedgerComparisonSize probe target = none) :
    compareFixedLedgerKey schedule target probe meter = (.ok (compareLedgerKeyFields probe target), meter) := by
  simp [compareFixedLedgerKey, probeSupported, targetFixed, different]

theorem fixed_ledger_comparison_success
    (accepted : (compareFixedLedgerKey schedule target probe meter).1 = .ok order) :
    order = compareLedgerKeyFields probe target := by
  unfold compareFixedLedgerKey at accepted
  split at accepted
  · split at accepted
    · exact (Except.ok.inj accepted).symm
    · exact fixed_compare_result accepted
  · simp at accepted

theorem fixed_ledger_key_fields_injective
    (fixed : fixedLedgerKey target = true)
    (same : ledgerKeyFields probe = ledgerKeyFields target) : probe = target := by
  have tag := congrArg Prod.fst same
  cases target <;> simp [fixedLedgerKey] at fixed
  all_goals cases probe <;> simp [ledgerKeyFields] at tag
  case Account.Account a b =>
    rcases a with ⟨a⟩
    rcases b with ⟨b⟩
    have same := public_key_bytes_injective (congrArg (fun x : LedgerKeyFields => x.2.1) same)
    cases same
    rfl
  case Trustline.Trustline b a =>
    rcases a with ⟨a, aAsset⟩
    rcases b with ⟨b, bAsset⟩
    have sameAccount : a = b := public_key_bytes_injective (congrArg (fun x : LedgerKeyFields => x.2.1) same)
    have sameAsset : aAsset = bAsset := trustline_asset_fields_injective (congrArg (fun x : LedgerKeyFields => x.2.2) same)
    subst b bAsset
    rfl
  case ContractCode.ContractCode a b =>
    rcases a with ⟨a⟩
    rcases b with ⟨b⟩
    have same := key_bytes_injective (congrArg (fun x : LedgerKeyFields => x.2.1) same)
    cases same
    rfl

end FixedLedgerCompare

private theorem then_if_equal_result (current : Except HostError Ordering × Meter)
    (next : Meter → Except HostError Ordering × Meter) (first tail : Ordering)
    (firstLaw : ∀ found, current.1 = .ok found → found = first)
    (tailLaw : ∀ start found, (next start).1 = .ok found → found = tail)
    (accepted : (thenIfEqual current next).1 = .ok result) :
    result = first.then tail := by
  rcases current with ⟨observed, charged⟩
  cases observed with
  | error error => contradiction
  | ok observed =>
    have exactFirst := firstLaw observed rfl
    subst first
    cases observed with
    | lt => exact (Except.ok.inj accepted).symm
    | eq => exact tailLaw charged result accepted
    | gt => exact (Except.ok.inj accepted).symm

/-- Each successful charged comparison of contract data returns the
lexicographic order of address, key and durability. The key law applies
only if execution reaches the ScVal comparison. -/
private theorem contract_data_comparison_with_owner_success
    {schedule : Schedule} {compareScVal : ScValComparison}
    {compareOwner : LedgerKeyContractData → Meter → Except HostError Ordering × Meter}
    {ownerOrder : Ordering} {key : ByteArray} {durability : ContractDataDurability}
    {probe : LedgerKeyContractData} {meter : Meter} {order scValOrder : Ordering}
    (ownerLaw : ∀ found, (compareOwner probe meter).1 = .ok found → found = ownerOrder)
    (keyLaw : ∀ start found, (compareScVal probe.key key start).1 = .ok found → found = scValOrder)
    (accepted : (compareContractDataWithAddress schedule compareScVal compareOwner key durability (.ContractData probe) meter).1 =
      .ok order) :
    order = ownerOrder.then
      (scValOrder.then (compare (durabilityRank probe.durability) (durabilityRank durability))) := by
  have rank : durabilityOrder probe.durability durability =
      compare (durabilityRank probe.durability) (durabilityRank durability) := by
    cases probe.durability <;> cases durability <;> rfl
  rw [← rank]
  unfold compareContractDataWithAddress at accepted
  refine then_if_equal_result _ _ _ _ ownerLaw ?_ accepted
  intro start result reached
  exact then_if_equal_result _ _ _ _ (keyLaw start) (fun _ _ h => fixed_compare_result h) reached

theorem contract_data_comparison_success
    {schedule : Schedule} {compareScVal : ScValComparison}
    {contract : ContractId} {key : ByteArray} {durability : ContractDataDurability}
    {probe : LedgerKeyContractData} {meter : Meter} {order scValOrder : Ordering}
    (keyLaw : ∀ start found, (compareScVal probe.key key start).1 = .ok found → found = scValOrder)
    (accepted : (compareContractData schedule compareScVal contract key durability (.ContractData probe) meter).1 =
      .ok order) :
    order = (addressAgainstContract probe.contract contract).then
      (scValOrder.then (compare (durabilityRank probe.durability) (durabilityRank durability))) :=
  contract_data_comparison_with_owner_success (fun _ result => fixed_compare_result result) keyLaw accepted

theorem account_data_comparison_success
    {schedule : Schedule} {compareScVal : ScValComparison}
    {account : AccountId} {key : ByteArray} {durability : ContractDataDurability}
    {probe : LedgerKeyContractData} {meter : Meter} {order scValOrder : Ordering}
    (keyLaw : ∀ start found, (compareScVal probe.key key start).1 = .ok found → found = scValOrder)
    (accepted : (compareAccountData schedule compareScVal account key durability (.ContractData probe) meter).1 =
      .ok order) :
    order = (addressAgainstAccount probe.contract account).then
      (scValOrder.then (compare (durabilityRank probe.durability) (durabilityRank durability))) :=
  contract_data_comparison_with_owner_success (fun _ result => fixed_compare_result result) keyLaw accepted

def compareDataWithOwnerOrder (schedule : Schedule) (compareScVal : ScValComparison)
    (ownerOrder : ScAddress → Ordering) (key : ByteArray) (durability : ContractDataDurability) :
    KeyComparison LedgerKey :=
  compareContractDataWithAddress schedule compareScVal
    (fun probe => chargeCompare schedule MapLookupMir.addressSize (fun _ => ownerOrder probe.contract))
    key durability

theorem data_with_owner_order_comparison_success
    {schedule : Schedule} {compareScVal : ScValComparison} {ownerOrder : ScAddress → Ordering}
    {key : ByteArray} {durability : ContractDataDurability} {probe : LedgerKeyContractData}
    {meter : Meter} {order scValOrder : Ordering}
    (keyLaw : ∀ start found, (compareScVal probe.key key start).1 = .ok found → found = scValOrder)
    (accepted : (compareDataWithOwnerOrder schedule compareScVal ownerOrder key durability
      (.ContractData probe) meter).1 = .ok order) :
    order = (ownerOrder probe.contract).then
      (scValOrder.then (compare (durabilityRank probe.durability) (durabilityRank durability))) :=
  contract_data_comparison_with_owner_success (fun _ result => fixed_compare_result result) keyLaw accepted

theorem unsupported_probe_is_uncharged (rejected : Bridge.supported probe = false) :
    compareContractData schedule compareScVal target key durability probe meter =
      (.error Bridge.internalError, meter) := by
  cases probe <;> simp_all [Bridge.supported, compareContractData, compareContractDataWithAddress]

theorem address_charge_error_stops_comparison
    {failure : MeterError} {charged : Meter}
    (failed : fixedCompareCharge schedule meter MapLookupMir.addressSize = (.error failure, charged)) :
    compareContractData schedule compareScVal target key durability (.ContractData probe) meter =
      (.error (meterError failure), charged) := by
  simp [compareContractData, compareContractDataWithAddress, addressCharge, chargeCompare, failed, thenIfEqual]

theorem scval_comparison_error_skips_durability
    (addressed : addressCharge schedule probe target meter = (.ok .eq, afterAddress))
    (rejected : compareScVal probe.key key afterAddress = (.error error, afterScVal)) :
    compareContractData schedule compareScVal target key durability (.ContractData probe) meter =
      (.error error, afterScVal) := by
  simp [compareContractData, compareContractDataWithAddress, addressed, rejected, thenIfEqual]

theorem durability_charge_error_is_returned
    {failure : MeterError} {charged : Meter}
    (addressed : addressCharge schedule probe target meter = (.ok .eq, afterAddress))
    (equal : compareScVal probe.key key afterAddress = (.ok .eq, afterScVal))
    (failed : fixedCompareCharge schedule afterScVal MapLookupMir.durabilitySize = (.error failure, charged)) :
    compareContractData schedule compareScVal target key durability (.ContractData probe) meter =
      (.error (meterError failure), charged) := by
  simp [compareContractData, compareContractDataWithAddress, addressed, equal, thenIfEqual, chargeCompare, failed]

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

/-- A successful search for a known key returns its ordered position.
Comparison errors can occur at any probe and are excluded by success. -/
theorem search_range_success_finds_target (cmp : KeyComparison Key) (values : Array Key)
    (target : Nat)
    (ordered : ∀ i (inBounds : i < values.size) initial order,
      (cmp values[i] initial).1 = .ok order → order = compare i target)
    (base size : Nat) (bound : base + size ≤ values.size) (meter : Meter)
    (inside : base ≤ target ∧ target < base + size)
    (success : (searchRange cmp values base size bound meter).result = .ok result) :
    result = .found target := by
  have positive : 0 < size := by omega
  rw [searchRange, dite_eq_left positive] at success
  dsimp only at success
  let mid := base + size / 2
  have fits : mid < values.size := by dsimp [mid]; omega
  cases checked : cmp values[mid] meter with
  | mk outcome compared =>
    change cmp (getElem values (base + size / 2) (by omega)) meter = _ at checked
    rw [checked] at success
    cases outcome with
    | error error => simp [recordProbe] at success
    | ok order =>
      have orderAt := ordered mid fits meter order (congrArg Prod.fst checked)
      cases order with
      | eq =>
        have same := Nat.compare_eq_eq.mp orderAt.symm
        change base + size / 2 = target at same
        simpa [recordProbe, same] using success.symm
      | lt =>
        have later : base + size / 2 < target := Nat.compare_eq_lt.mp orderAt.symm
        exact search_range_success_finds_target cmp values target ordered (mid + 1)
          (size - (size / 2 + 1)) (by dsimp [mid]; omega) compared (by dsimp [mid]; omega) success
      | gt =>
        have earlier : target < base + size / 2 := Nat.compare_eq_gt.mp orderAt.symm
        exact search_range_success_finds_target cmp values target ordered base
          (size / 2) (by omega) compared (by omega) success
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

theorem keyed_success_reads_target (schedule : Schedule) (entrySize : UInt64)
    (rows : Array (Key × α)) (cmp : KeyComparison Key) (meter : Meter)
    (target : Nat) (inBounds : target < rows.size)
    (ordered : ∀ i (fits : i < rows.size) initial order,
      (cmp rows[i].1 initial).1 = .ok order → order = compare i target)
    (read : (getByKey schedule entrySize rows cmp meter).1 = .ok value) :
    value = some rows[target].2 := by
  cases paid : searchCharge schedule meter entrySize rows.size with
  | mk check charged =>
    cases check with
    | error failure => simp [getByKey, get, paid] at read
    | ok paidUnit =>
      cases paidUnit
      let receipt := search cmp (rows.map Prod.fst) charged
      cases found : receipt.result with
      | error error =>
        change (search cmp (rows.map Prod.fst) charged).result = _ at found
        simp [getByKey, get, paid, found, Except.map] at read
      | ok position =>
        have index := search_range_success_finds_target cmp (rows.map Prod.fst) target
          (by simpa using ordered) 0 (rows.map Prod.fst).size (by simp) charged
          (by simpa using inBounds) found
        subst position
        change (search cmp (rows.map Prod.fst) charged).result = _ at found
        cases hit : hitCharge schedule receipt.meter entrySize with
        | mk checkHit afterRead =>
          change hitCharge schedule (search cmp (rows.map Prod.fst) charged).meter entrySize = _ at hit
          cases checkHit with
          | error failure => simp [getByKey, get, paid, found, hit, Except.map] at read
          | ok readUnit =>
            cases readUnit
            simpa [getByKey, get, paid, found, hit, Except.map, getElem?_pos rows target inBounds] using read.symm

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

def LocatedKey (cmp : KeyComparison α) (keys : Array α) :
    SorobanLean.Host.VectorModel.SearchResult → Prop
  | .found index => ∃ (fits : index < keys.size) (reached : Meter), (cmp keys[index] reached).1 = .ok .eq
  | .missing index => index ≤ keys.size

private theorem searchRange_locates_key (cmp : KeyComparison α) (keys : Array α)
    (base size : Nat) (bounds : base + size ≤ keys.size) (meter : Meter)
    (returned : (searchRange cmp keys base size bounds meter).result = .ok location) :
    LocatedKey cmp keys location := by
  by_cases positive : 0 < size
  · rw [searchRange, dite_eq_left positive] at returned
    dsimp only at returned
    have fits : base + size / 2 < keys.size := by omega
    rcases compared : cmp keys[base + size / 2] meter with ⟨result, reached⟩
    rw [compared] at returned
    cases result with
    | error error => contradiction
    | ok order =>
      cases order with
      | eq =>
        change Except.ok (SorobanLean.Host.VectorModel.SearchResult.found (base + size / 2)) =
          Except.ok location at returned
        cases returned
        exact ⟨fits, meter, congrArg Prod.fst compared⟩
      | lt =>
        exact searchRange_locates_key cmp keys (base + size / 2 + 1)
          (size - (size / 2 + 1)) (by omega) reached returned
      | gt => exact searchRange_locates_key cmp keys base (size / 2) (by omega) reached returned
  · rw [searchRange, dite_eq_right positive] at returned
    cases returned
    change base ≤ keys.size
    omega
termination_by size
decreasing_by all_goals omega

/-- A successful search hit records the comparison that found it. A miss
returns an insertion index within the array bounds. -/
theorem search_locates_key (cmp : KeyComparison α) (keys : Array α) (meter : Meter)
    (returned : (search cmp keys meter).result = .ok location) :
    LocatedKey cmp keys location :=
  searchRange_locates_key cmp keys 0 keys.size (by simp) meter returned

end NativeStorageHas.MapLookup
