import NativeStorageHas.ScValCompare
import NativeStorageHas.AdmissionMir

namespace NativeStorageHas.StorageAdmission

open Aeneas.Std (U32)
open SorobanLean.Host.Budget
open NativeStorageHas.Code.host.error (HostError)
open NativeStorageHas.Code.stellar_xdr.generated.ledger_key (LedgerKey)
open NativeStorageHas.Bridge (Entry internalError supported)

abbrev Step (α : Type) := ExceptT HostError (StateM Meter) α
abbrev Rows (α : Type) := Array (LedgerKey × α)
abbrev KeyOrder := LedgerKey → MapLookup.KeyComparison LedgerKey

structure TtlMeta where
  liveUntil : U32
  rentSize : U32

structure LedgerInput where
  encoded : Option ByteArray
  ttl : Option TtlMeta

structure Admitted where
  footprint : Rows Bool
  ledger : Rows (Option Entry)
  rentSizes : List (Option U32)

structure Effects where
  compare : KeyOrder
  cloneKey : LedgerKey → Step Unit

/-- Reuse the durable lookup comparator during construction when the
target is a contract's data key. Other ledger targets stay projected. -/
def Effects.withContractComparison (effects : Effects) (schedule : Schedule) (depth : Nat)
    (remaining : MapLookup.ScValComparison) : Effects :=
  { effects with compare := fun target =>
      match target with
      | .ContractData data =>
        match data.contract with
        | .Contract contract =>
          MapLookup.compareContractData schedule (ScValCompare.compareProjected schedule depth remaining)
            contract data.key data.durability
        | _ => effects.compare target
      | _ => effects.compare target }

private def charged (effect : Meter → Except MeterError Unit × Meter) : Step Unit :=
  ExceptT.mk fun meter =>
    let (result, next) := effect meter
    (result.mapError MapLookup.meterError, next)

private def adopt (effect : Meter → Except HostError α × Meter) : Step α :=
  ExceptT.mk effect

private def mapBounds : HostError := ⟨4, 1⟩

private def alloc (schedule : Schedule) (size : UInt64) : Step Unit :=
  charged fun meter => bulkCharge schedule meter KeyAllocationMir.kind KeyAllocationMir.iterations (some size)

private def copy (schedule : Schedule) (size : UInt64) : Step Unit :=
  charged fun meter => bulkCharge schedule meter MapLookupMir.kind KeyAllocationMir.iterations (some size)

private def validateOrder (compare : KeyOrder) (previous : LedgerKey) :
    List (LedgerKey × α) → Step Unit
  | [] => pure ()
  | (key, _) :: rest => do
    let order ← adopt (compare key previous)
    if order = .lt then validateOrder compare key rest else throw ⟨4, 2⟩

/-- The native rebuild charges a deep clone of the vector and scans its
keys for strict increase. Both durable row types have shallow substructure:
cloning an Rc bumps its count without cloning the referent. -/
private def rebuild (schedule : Schedule) (size : UInt64) (compare : KeyOrder)
    (rows : Rows α) : Step Unit := do
  unless rows.size < 2^32 do throw mapBounds
  let bytes := satMul size (UInt64.ofNat rows.size)
  copy schedule AdmissionMir.vectorHeaderSize
  alloc schedule bytes
  copy schedule bytes
  copy schedule bytes
  if let first :: rest := rows.toList then validateOrder compare first.1 rest

/-- Mirror the audited insertion's access charge, search and rebuild. -/
def insert (schedule : Schedule) (size : UInt64) (compare : KeyOrder)
    (rows : Rows α) (key : LedgerKey) (value : α) : Step (Rows α) := do
  charged fun meter => MapLookup.hitCharge schedule meter size
  charged fun meter => MapLookup.searchCharge schedule meter size rows.size
  let location ← adopt fun meter =>
    let receipt := MapLookup.search (compare key) (rows.map Prod.fst) meter
    (receipt.result, receipt.meter)
  let next ← match location with
    | .found index =>
      if index = 2^64 - 2 then throw mapBounds
      else pure (rows.setIfInBounds index (key, value))
    | .missing index =>
      if rows.size = 2^32 - 1 then throw mapBounds
      else pure (rows.insertIdxIfInBounds index (key, value))
  rebuild schedule size compare next
  return next

/-- Once the charged search finds a row, any successful rebuild returns
the replacement at that index. The rebuild's charges may still fail. -/
theorem insert_found_replaces_row (schedule : Schedule) (size : UInt64) (compare : KeyOrder)
    (rows : Rows α) (key : LedgerKey) (value : α)
    (access : MapLookup.hitCharge schedule meter size = (.ok (), afterAccess))
    (searchCharge : MapLookup.searchCharge schedule afterAccess size rows.size = (.ok (), afterSearch))
    (found : (MapLookup.search (compare key) (rows.map Prod.fst) afterSearch).result = .ok (.found index))
    (ran : (insert schedule size compare rows key value).run meter = (.ok next, chargedMeter)) :
    next = rows.setIfInBounds index (key, value) := by
  by_cases bound : index = 18446744073709551614
  · simp [insert, charged, adopt, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
      StateT.bind, StateT.pure, Pure.pure, access, searchCharge, found, Except.mapError,
      bound, throw, throwThe, MonadExceptOf.throw, ExceptT.pure] at ran
    cases ran
  · cases rebuilt : (rebuild schedule size compare (rows.setIfInBounds index (key, value))).run
        (MapLookup.search (compare key) (rows.map Prod.fst) afterSearch).meter with
    | mk outcome rebuiltMeter =>
      change rebuild schedule size compare (rows.setIfInBounds index (key, value))
        (MapLookup.search (compare key) (rows.map Prod.fst) afterSearch).meter = _ at rebuilt
      cases outcome <;> simp [insert, charged, adopt, Bind.bind, ExceptT.bind, ExceptT.bindCont,
        ExceptT.run, ExceptT.mk, StateT.bind, StateT.pure, Pure.pure, ExceptT.pure,
        access, searchCharge, found, Except.mapError, bound, rebuilt] at ran
      all_goals cases ran
      rfl

/-- Insertion success entails success of the two charges and the live
search that precede the rebuild. -/
theorem insert_success_search (schedule : Schedule) (size : UInt64) (compare : KeyOrder)
    (rows : Rows α) (key : LedgerKey) (value : α)
    (ran : (insert schedule size compare rows key value).run meter = (.ok next, chargedMeter)) :
    ∃ afterAccess afterSearch position,
      MapLookup.hitCharge schedule meter size = (.ok (), afterAccess) ∧
      MapLookup.searchCharge schedule afterAccess size rows.size = (.ok (), afterSearch) ∧
      (MapLookup.search (compare key) (rows.map Prod.fst) afterSearch).result = .ok position := by
  cases access : MapLookup.hitCharge schedule meter size with
  | mk outcome afterAccess =>
    cases outcome with
    | error failure =>
      simp [insert, charged, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
        StateT.bind, StateT.pure, Pure.pure, access, Except.mapError] at ran
      cases ran
    | ok accepted =>
      cases accepted
      cases charge : MapLookup.searchCharge schedule afterAccess size rows.size with
      | mk outcome afterSearch =>
        cases outcome with
        | error failure =>
          simp [insert, charged, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
            StateT.bind, StateT.pure, Pure.pure, access, charge, Except.mapError] at ran
          cases ran
        | ok accepted =>
          cases accepted
          cases found : (MapLookup.search (compare key) (rows.map Prod.fst) afterSearch).result with
          | error failure =>
            simp [insert, charged, adopt, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run,
              ExceptT.mk, StateT.bind, StateT.pure, Pure.pure, access, charge, found, Except.mapError] at ran
            cases ran
          | ok position => exact ⟨afterAccess, afterSearch, position, rfl, charge, found⟩

/-- For an existing target in an ordered ledger, a successful insertion
updates the original position independently of which probes were charged. -/
theorem insert_success_replaces_ordered_row (schedule : Schedule) (size : UInt64)
    (compareKey : KeyOrder) (rows : Rows α) (key : LedgerKey) (value : α)
    (target : Nat) (inBounds : target < rows.size)
    (ordered : ∀ i (inBounds : i < rows.size) initial order,
      (compareKey key rows[i].1 initial).1 = .ok order → order = compare i target)
    (ran : (insert schedule size compareKey rows key value).run meter = (.ok next, chargedMeter)) :
    next = rows.setIfInBounds target (key, value) := by
  obtain ⟨afterAccess, afterSearch, position, access, charge, found⟩ :=
    insert_success_search schedule size compareKey rows key value ran
  have whereFound := MapLookup.search_range_success_finds_target (compareKey key)
    (rows.map Prod.fst) target (by simpa using ordered) 0 (rows.map Prod.fst).size (by simp)
    afterSearch (by simpa using inBounds) found
  subst position
  exact insert_found_replaces_row schedule size compareKey rows key value access charge found ran

def hasDurability : LedgerKey → Bool
  | .ContractData _ | .ContractCode _ => true
  | _ => false

/-- Interpret the release enforcing-mode TTL branch. An absent value
occupies a slot with no TTL. The Host defers decoding present entry bytes. -/
def admitEntry (key : LedgerKey) (ledgerNum : U32) (input : LedgerInput) :
    Except HostError (Option Entry) :=
  match input.encoded, input.ttl, hasDurability key with
  | none, none, _ => .ok none
  | some bytes, none, false => .ok (some (bytes, none))
  | some bytes, some ttlMeta, true =>
    if ttlMeta.liveUntil.val < ledgerNum.val then .error internalError
    else .ok (some (bytes, some ttlMeta.liveUntil))
  | _, _, _ => .error internalError

private def checkKey (key : LedgerKey) : Step Unit :=
  if supported key then pure () else throw internalError

private def prepareKey (schedule : Schedule) (effects : Effects) (key : LedgerKey) : Step Unit := do
  checkKey key
  effects.cloneKey key
  charged fun meter =>
    bulkCharge schedule meter KeyAllocationMir.kind KeyAllocationMir.iterations KeyAllocationMir.input

private def addFootprint (schedule : Schedule) (effects : Effects) (map : Rows Bool)
    (item : LedgerKey × Bool) : Step (Rows Bool) := do
  prepareKey schedule effects item.1
  insert schedule MapLookupMir.footprintSize effects.compare map item.1 item.2

private def addLedger (schedule : Schedule) (effects : Effects) (ledgerNum : U32)
    (map : Rows (Option Entry)) (item : LedgerKey × LedgerInput) : Step (Rows (Option Entry)) := do
  let (key, input) := item
  prepareKey schedule effects key
  if let some bytes := input.encoded then
    let size := UInt64.ofNat bytes.size
    alloc schedule size
    copy schedule size
    alloc schedule AdmissionMir.lazyEntrySize
  let slot ← adopt fun meter => (admitEntry key ledgerNum input, meter)
  insert schedule MapLookupMir.storageSize effects.compare map key slot

def buildFootprint (schedule : Schedule) (effects : Effects)
    (readOnly readWrite : List LedgerKey) : Step (Rows Bool) :=
  let access := (readWrite.map (·, true)) ++ (readOnly.map (·, false))
  access.foldlM (addFootprint schedule effects) #[]

/-- Ledger entry inputs and rent metadata follow RO then RW. The
footprint inserts RW then RO, using the same two lists of declared keys. -/
def build (schedule : Schedule) (effects : Effects) (ledgerNum : U32)
    (readOnly readWrite : List LedgerKey) (inputs : List LedgerInput) : Step Admitted := do
  let footprint ← buildFootprint schedule effects readOnly readWrite
  let keys := readOnly ++ readWrite
  if keys.length = inputs.length then
    let ledger ← (keys.zip inputs).foldlM (addLedger schedule effects ledgerNum) #[]
    return ⟨footprint, ledger, inputs.map (fun entry => entry.ttl.map (·.rentSize))⟩
  else throw internalError

theorem count_mismatch_stops_before_ledger (schedule : Schedule)
    (ready : (buildFootprint schedule effects readOnly readWrite).run start = (.ok footprint, afterFootprint))
    (mismatch : (readOnly ++ readWrite).length ≠ inputs.length) :
    (build schedule effects ledgerNum readOnly readWrite inputs).run start =
      (.error internalError, afterFootprint) := by
  simp only [build, Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk] at ⊢
  change (buildFootprint schedule effects readOnly readWrite) start = _ at ready
  rw [StateT.bind]
  rw [ready]
  simp only [List.length_append] at mismatch
  simp [ExceptT.bindCont, mismatch, Bind.bind]
  rfl

theorem absent_slot_is_admitted (key : LedgerKey) (ledgerNum : U32) :
    admitEntry key ledgerNum ⟨none, none⟩ = .ok none := by
  simp [admitEntry]

theorem expired_durable_slot_rejected
    (durable : hasDurability key = true) (expired : ttlMeta.liveUntil.val < ledgerNum.val) :
    admitEntry key ledgerNum ⟨some bytes, some ttlMeta⟩ = .error internalError := by
  simp [admitEntry, durable, expired]

theorem live_durable_slot_preserves_lazy_bytes_and_ttl
    (durable : hasDurability key = true) (live : ledgerNum.val ≤ ttlMeta.liveUntil.val) :
    admitEntry key ledgerNum ⟨some bytes, some ttlMeta⟩ = .ok (some (bytes, some ttlMeta.liveUntil)) := by
  simp [admitEntry, durable, Nat.not_lt_of_ge live]

theorem absent_slot_with_ttl_is_rejected (key : LedgerKey) (ledgerNum : U32) (ttlMeta : TtlMeta) :
    admitEntry key ledgerNum ⟨none, some ttlMeta⟩ = .error internalError := by
  simp [admitEntry]

end NativeStorageHas.StorageAdmission
