import NativeStorageHas.ScValCompare
import NativeStorageHas.AdmissionMir
import NativeStorageHas.LazyEntryMir
import SorobanLean.Host.LedgerContext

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

structure ResourceFootprint where
  readOnly : List LedgerKey
  readWrite : List LedgerKey

abbrev RestoredKeys := Option (Rows Unit)

structure Effects where
  compare : KeyOrder
  cloneKey : LedgerKey → Step Unit

/-- Use native metered ordering for the represented enforcing ledger keys. -/
def Effects.withContractComparison (effects : Effects) (schedule : Schedule) (depth : Nat)
    (remaining : MapLookup.ScValComparison) : Effects :=
  { effects with compare := ScValCompare.compareLedger schedule depth remaining }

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

/-- The enforcing invocation snapshots the admitted storage map before
constructing the Host. The map header and buffer are copied, and its
rows are shallow, so no ledger key or lazy entry referent is cloned. -/
def cloneInitialSnapshot (schedule : Schedule) (admitted : Admitted) : Step (Rows (Option Entry)) :=
  ExceptT.mk fun start =>
    let bytes := satMul MapLookupMir.storageSize (UInt64.ofNat admitted.ledger.size)
    match bulkCharge schedule start MapLookupMir.kind KeyAllocationMir.iterations
      (some AdmissionMir.vectorHeaderSize) with
    | (.error failure, reached) => (.error (MapLookup.meterError failure), reached)
    | (.ok (), afterHeader) =>
      match bulkCharge schedule afterHeader KeyAllocationMir.kind KeyAllocationMir.iterations (some bytes) with
      | (.error failure, reached) => (.error (MapLookup.meterError failure), reached)
      | (.ok (), afterAlloc) =>
        match bulkCharge schedule afterAlloc MapLookupMir.kind KeyAllocationMir.iterations (some bytes) with
        | (.error failure, reached) => (.error (MapLookup.meterError failure), reached)
        | (.ok (), reached) => (.ok admitted.ledger, reached)

theorem clone_initial_snapshot_preserves_rows
    (cloned : (cloneInitialSnapshot schedule admitted).run start = (.ok snapshot, reached)) :
    snapshot = admitted.ledger := by
  simp only [cloneInitialSnapshot, ExceptT.run, ExceptT.mk] at cloned
  split at cloned
  · cases cloned
  · split at cloned
    · cases cloned
    · split at cloned
      · cases cloned
      · cases cloned
        rfl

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

/-- The outer Host charges the complete input length before parsing XDR. -/
def decodeResources (schedule : Schedule)
    (decodeXdr : ByteArray → Except HostError ResourceFootprint) (bytes : ByteArray) : Step ResourceFootprint :=
  adopt fun start =>
    match bulkCharge schedule start LazyEntryMir.deserKind KeyAllocationMir.iterations
      (some (UInt64.ofNat bytes.size)) with
    | (.error failure, reached) => (.error (MapLookup.meterError failure), reached)
    | (.ok (), reached) => (decodeXdr bytes, reached)

private def insertRestoredKey (schedule : Schedule) (effects : Effects) (readWrite : List LedgerKey)
    (keys : Rows Unit) (index : U32) : Step (Rows Unit) :=
  match readWrite[index.val]? with
  | none => throw internalError
  | some key => do
    effects.cloneKey key
    -- Rc<LedgerKey> (16), unit (0), tuple overhead (8).
    insert schedule 24 effects.compare keys key ()

/-- Insertion follows the supplied indices, including repeated indices.
Invalid indices fail before the corresponding key clone or insertion. -/
def buildRestoredKeys (schedule : Schedule) (effects : Effects)
    (readWrite : List LedgerKey) (indices : List U32) : Step RestoredKeys :=
  match indices with
  | [] => pure none
  | _ :: _ => do
    let rows ← indices.foldlM (insertRestoredKey schedule effects readWrite) #[]
    return some rows

theorem restored_index_out_of_bounds
    (invalid : readWrite[index.val]? = none) :
    (buildRestoredKeys schedule effects readWrite (index :: tail)).run start =
      (.error internalError, start) := by
  simp only [buildRestoredKeys, List.foldlM_cons, insertRestoredKey, invalid]
  rfl

def prepareResources (schedule : Schedule) (effects : Effects)
    (decodeXdr : ByteArray → Except HostError ResourceFootprint) (bytes : ByteArray)
    (restoredIndices : List U32) : Step (ResourceFootprint × RestoredKeys) := do
  let declared ← decodeResources schedule decodeXdr bytes
  let restored ← buildRestoredKeys schedule effects declared.readWrite restoredIndices
  return (declared, restored)

theorem resource_decode_failure_precedes_restored_keys
    (rejected : (decodeResources schedule decodeXdr bytes).run start = (.error error, reached)) :
    (prepareResources schedule effects decodeXdr bytes indices).run start = (.error error, reached) := by
  change decodeResources schedule decodeXdr bytes start = _ at rejected
  simp only [prepareResources, Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind, rejected]
  rfl

theorem restored_key_failure_preserves_meter
    (decoded : (decodeResources schedule decodeXdr bytes).run start = (.ok declared, afterDecode))
    (rejected : (buildRestoredKeys schedule effects declared.readWrite indices).run afterDecode =
      (.error error, reached)) :
    (prepareResources schedule effects decodeXdr bytes indices).run start = (.error error, reached) := by
  change decodeResources schedule decodeXdr bytes start = _ at decoded
  change buildRestoredKeys schedule effects declared.readWrite indices afterDecode = _ at rejected
  simp only [prepareResources, Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind, decoded]
  simp only [ExceptT.bindCont, StateT.bind, rejected]
  rfl

theorem resource_decoder_is_metered
    (accepted : (decodeResources schedule decodeXdr bytes).run start = (.ok declared, reached)) :
    bulkCharge schedule start LazyEntryMir.deserKind KeyAllocationMir.iterations
      (some (UInt64.ofNat bytes.size)) = (.ok (), reached) ∧ decodeXdr bytes = .ok declared := by
  simp only [decodeResources, adopt, ExceptT.run, ExceptT.mk] at accepted
  split at accepted
  · cases accepted
  · rename_i afterCharge charged
    have same : afterCharge = reached := congrArg Prod.snd accepted
    rw [same] at charged
    exact ⟨charged, congrArg Prod.fst accepted⟩

def buildFootprint (schedule : Schedule) (effects : Effects)
    (readOnly readWrite : List LedgerKey) : Step (Rows Bool) :=
  let access := (readWrite.map (·, true)) ++ (readOnly.map (·, false))
  access.foldlM (addFootprint schedule effects) #[]

private def buildLedger (schedule : Schedule) (effects : Effects) (ledgerNum : U32)
    (footprint : Rows Bool) (keys : List LedgerKey) (inputs : List LedgerInput) : Step Admitted := do
  if keys.length = inputs.length then
    let ledger ← (keys.zip inputs).foldlM (addLedger schedule effects ledgerNum) #[]
    return ⟨footprint, ledger, inputs.map (fun entry => entry.ttl.map (·.rentSize))⟩
  else throw internalError

/-- Ledger entry inputs and rent metadata follow RO then RW. The
footprint inserts RW then RO, using the same two lists of declared keys. -/
def build (schedule : Schedule) (effects : Effects) (ledgerNum : U32)
    (readOnly readWrite : List LedgerKey) (inputs : List LedgerInput) : Step Admitted := do
  let footprint ← buildFootprint schedule effects readOnly readWrite
  buildLedger schedule effects ledgerNum footprint (readOnly ++ readWrite) inputs

/-- Enforcing invocation validates the persistent minimum deadline after
the footprint charges and before any ledger-row validation or charges. -/
def buildWithMinimumTtl (schedule : Schedule) (effects : Effects) (ledgerNum minimumTtl : U32)
    (readOnly readWrite : List LedgerKey) (inputs : List LedgerInput) : Step Admitted := do
  let footprint ← buildFootprint schedule effects readOnly readWrite
  match SorobanLean.Host.LedgerContext.checkedLiveUntilLedger ledgerNum.bv minimumTtl.bv with
  | none => throw ⟨2, 7⟩
  | some _ => buildLedger schedule effects ledgerNum footprint (readOnly ++ readWrite) inputs

theorem build_minimum_ttl_overflow
    (ready : (buildFootprint schedule effects readOnly readWrite).run start = (.ok footprint, afterFootprint))
    (overflow : SorobanLean.Host.LedgerContext.checkedLiveUntilLedger ledgerNum.bv minimumTtl.bv = none) :
    (buildWithMinimumTtl schedule effects ledgerNum minimumTtl readOnly readWrite inputs).run start =
      (.error ⟨2, 7⟩, afterFootprint) := by
  change buildFootprint schedule effects readOnly readWrite start = _ at ready
  simp only [buildWithMinimumTtl, Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind, ready]
  simp only [ExceptT.bindCont, overflow]
  rfl

theorem count_mismatch_stops_before_ledger (schedule : Schedule)
    (ready : (buildFootprint schedule effects readOnly readWrite).run start = (.ok footprint, afterFootprint))
    (mismatch : (readOnly ++ readWrite).length ≠ inputs.length) :
    (build schedule effects ledgerNum readOnly readWrite inputs).run start =
      (.error internalError, afterFootprint) := by
  simp only [build, buildLedger, Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk] at ⊢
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

private theorem insert_missing_inserts_row (schedule : Schedule) (size : UInt64) (compare : KeyOrder)
    (rows : Rows α) (key : LedgerKey) (value : α)
    (access : MapLookup.hitCharge schedule meter size = (.ok (), afterAccess))
    (searchCharge : MapLookup.searchCharge schedule afterAccess size rows.size = (.ok (), afterSearch))
    (missing : (MapLookup.search (compare key) (rows.map Prod.fst) afterSearch).result = .ok (.missing index))
    (ran : (insert schedule size compare rows key value).run meter = (.ok next, chargedMeter)) :
    next = rows.insertIdxIfInBounds index (key, value) := by
  by_cases bound : rows.size = 4294967295
  · simp only [bound] at searchCharge
    simp [insert, charged, adopt, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk,
      StateT.bind, StateT.pure, Pure.pure, access, searchCharge, missing, Except.mapError,
      bound, throw, throwThe, MonadExceptOf.throw, ExceptT.pure] at ran
    cases ran
  · cases rebuilt : (rebuild schedule size compare (rows.insertIdxIfInBounds index (key, value))).run
        (MapLookup.search (compare key) (rows.map Prod.fst) afterSearch).meter with
    | mk outcome rebuiltMeter =>
      change rebuild schedule size compare (rows.insertIdxIfInBounds index (key, value))
        (MapLookup.search (compare key) (rows.map Prod.fst) afterSearch).meter = _ at rebuilt
      cases outcome <;> simp [insert, charged, adopt, Bind.bind, ExceptT.bind, ExceptT.bindCont,
        ExceptT.run, ExceptT.mk, StateT.bind, StateT.pure, Pure.pure, ExceptT.pure,
        access, searchCharge, missing, Except.mapError, bound, rebuilt] at ran
      all_goals cases ran
      rfl

private theorem replaced_row_key_set {rows : Rows α} {key : LedgerKey} {value : α} {index : Nat}
    (fits : index < rows.size) (same : rows[index].1 = key) :
    (rows.setIfInBounds index (key, value)).map Prod.fst = rows.map Prod.fst := by
  apply Array.ext
  · simp
  · intro j next old
    have original : j < rows.size := by simpa using old
    simp only [Array.getElem_map]
    by_cases atReplacement : index = j
    · subst j
      rw [Array.getElem_setIfInBounds_self, same]
    · rw [Array.getElem_setIfInBounds_ne original atReplacement]

/-- Admission preserves the exact key set. A charged comparison may fail.
When it returns equality, the comparator must identify the replaced key. -/
theorem insert_success_keys {schedule : Schedule} {size : UInt64} {compare : KeyOrder}
    {rows : Rows α} {key : LedgerKey} {value : α} {start reached : Meter} {next : Rows α}
    (equal : ∀ probe ∈ rows.map Prod.fst, ∀ meter,
      (compare key probe meter).1 = .ok .eq → probe = key)
    (ran : (insert schedule size compare rows key value).run start = (.ok next, reached)) :
    ∀ candidate, candidate ∈ next.map Prod.fst ↔ candidate = key ∨ candidate ∈ rows.map Prod.fst := by
  obtain ⟨afterAccess, afterSearch, location, access, chargedSearch, located⟩ :=
    insert_success_search schedule size compare rows key value ran
  have reachedKey := MapLookup.search_locates_key (compare key) (rows.map Prod.fst) afterSearch located
  intro candidate
  cases location with
  | found index =>
    obtain ⟨inside, reached, hit⟩ := reachedKey
    have fits : index < rows.size := by simpa using inside
    have member : (rows.map Prod.fst)[index] ∈ rows.map Prod.fst :=
      Array.mem_iff_getElem.mpr ⟨index, inside, rfl⟩
    have same : rows[index].1 = key := by
      simpa using equal _ member reached hit
    rw [insert_found_replaces_row schedule size compare rows key value access chargedSearch located ran,
      replaced_row_key_set fits same]
    have present : key ∈ rows.map Prod.fst := same ▸ (by simpa using member)
    exact ⟨Or.inr, fun h => h.elim (fun h => h.symm ▸ present) id⟩
  | missing index =>
    have inside : index ≤ rows.size := by simpa [MapLookup.LocatedKey] using reachedKey
    rw [insert_missing_inserts_row schedule size compare rows key value access chargedSearch located ran]
    have inserted : rows.insertIdxIfInBounds index (key, value) = rows.insertIdx index (key, value) inside := by
      simp [Array.insertIdxIfInBounds, inside]
    rw [inserted, Array.mem_map]
    constructor
    · rintro ⟨row, member, rfl⟩
      rcases Array.mem_insertIdx.mp member with rfl | old
      · exact .inl rfl
      · exact .inr (Array.mem_map.mpr ⟨row, old, rfl⟩)
    · rintro (same | member)
      · subst candidate
        exact ⟨(key, value), Array.mem_insertIdx.mpr (.inl rfl), rfl⟩
      · obtain ⟨row, old, rfl⟩ := Array.mem_map.mp member
        exact ⟨row, Array.mem_insertIdx.mpr (.inr old), rfl⟩

private theorem bind_success {action : Step α} {nextStep : α → Step β}
    (ran : (action >>= nextStep).run start = (.ok result, reached)) :
    ∃ value next, action.run start = (.ok value, next) ∧
      (nextStep value).run next = (.ok result, reached) := by
  rcases stepped : action.run start with ⟨outcome, next⟩
  change action start = _ at stepped
  simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk, StateT.bind, stepped] at ran
  cases outcome with
  | error error => cases ran
  | ok value => exact ⟨value, next, rfl, ran⟩

theorem prepare_resources_success
    (ran : (prepareResources schedule effects decodeXdr bytes indices).run start =
      (.ok (declared, restored), reached)) :
    ∃ afterDecode,
      (decodeResources schedule decodeXdr bytes).run start = (.ok declared, afterDecode) ∧
      (buildRestoredKeys schedule effects declared.readWrite indices).run afterDecode = (.ok restored, reached) := by
  unfold prepareResources at ran
  obtain ⟨_, afterDecode, decoded, ran⟩ := bind_success ran
  obtain ⟨_, _, restored, ran⟩ := bind_success ran
  cases ran
  exact ⟨afterDecode, decoded, restored⟩

theorem build_with_minimum_ttl_success
    (ran : (buildWithMinimumTtl schedule effects ledgerNum minimumTtl readOnly readWrite inputs).run start =
      (.ok admitted, reached)) :
    (∃ deadline, SorobanLean.Host.LedgerContext.checkedLiveUntilLedger ledgerNum.bv minimumTtl.bv = some deadline) ∧
      (build schedule effects ledgerNum readOnly readWrite inputs).run start = (.ok admitted, reached) := by
  cases checked : SorobanLean.Host.LedgerContext.checkedLiveUntilLedger ledgerNum.bv minimumTtl.bv with
  | none =>
    unfold buildWithMinimumTtl at ran
    obtain ⟨_, _, _, failed⟩ := bind_success ran
    rw [checked] at failed
    cases failed
  | some deadline =>
    exact ⟨⟨deadline, rfl⟩, by simpa only [buildWithMinimumTtl, checked, build] using ran⟩

private theorem insert_row_origin
    {schedule : Schedule} {size : UInt64} {compare : KeyOrder} {rows next : Rows α}
    (ran : (insert schedule size compare rows key value).run start = (.ok next, reached))
    (member : row ∈ next) : row = (key, value) ∨ row ∈ rows := by
  obtain ⟨afterAccess, afterSearch, location, access, paid, located⟩ :=
    insert_success_search schedule size compare rows key value ran
  cases location with
  | found index =>
    rw [insert_found_replaces_row schedule size compare rows key value access paid located ran] at member
    exact (Array.mem_or_eq_of_mem_setIfInBounds member).symm
  | missing index =>
    have inside : index ≤ rows.size := by
      simpa [MapLookup.LocatedKey] using
        MapLookup.search_locates_key (compare key) (rows.map Prod.fst) afterSearch located
    rw [insert_missing_inserts_row schedule size compare rows key value access paid located ran] at member
    simpa [Array.insertIdxIfInBounds, inside, Array.mem_insertIdx] using member

/-- A successful admission retains the supplied bytes and TTL exactly.
The absent value occupies a slot of its own. -/
theorem admit_entry_preserves_input (key : LedgerKey) (ledgerNum : U32) (input : LedgerInput)
    (accepted : admitEntry key ledgerNum input = .ok slot) :
    slot = input.encoded.map (fun bytes => (bytes, input.ttl.map (·.liveUntil))) := by
  rcases input with ⟨encoded, ttl⟩
  cases encoded <;> cases ttl <;> cases durable : hasDurability key <;>
    simp [admitEntry, durable] at accepted ⊢
  all_goals first | exact accepted.symm | (split at accepted <;> simp_all)

private theorem folded_row_origin {step : Rows α → β → Step (Rows α)}
    (Produced : β → LedgerKey × α → Prop)
    (origin : ∀ rows item start next reached, (step rows item).run start = (.ok next, reached) →
      ∀ row ∈ next, Produced item row ∨ row ∈ rows)
    (items : List β) (rows : Rows α)
    (ran : (items.foldlM step rows).run start = (.ok next, reached)) :
    ∀ row ∈ next, (∃ item ∈ items, Produced item row) ∨ row ∈ rows := by
  induction items generalizing rows start with
  | nil =>
    change (Except.ok rows, start) = _ at ran
    cases ran
    simp
  | cons item rest ih =>
    rw [List.foldlM_cons] at ran
    obtain ⟨updated, intermediate, stepped, continued⟩ := bind_success ran
    intro row member
    rcases ih updated continued row member with ⟨source, sourceMember, produced⟩ | present
    · exact .inl ⟨source, List.mem_cons_of_mem _ sourceMember, produced⟩
    · rcases origin rows item start updated intermediate stepped row present with produced | prior
      · exact .inl ⟨item, List.mem_cons_self, produced⟩
      · exact .inr prior

/-- A successful rebuild reaches a strict comparison for every adjacent pair. -/
def ComparedLess (compare : KeyOrder) (probe target : LedgerKey) : Prop :=
  ∃ (before after : Meter), compare target probe before = (.ok .lt, after)

private theorem validate_order_chain {compare : KeyOrder} {previous : LedgerKey}
    (rest : List (LedgerKey × α))
    (ran : (validateOrder compare previous rest).run start = (.ok (), reached)) :
    (previous :: rest.map Prod.fst).IsChain (ComparedLess compare) := by
  induction rest generalizing previous start with
  | nil => simp
  | cons row rest ih =>
    rw [validateOrder] at ran
    obtain ⟨order, next, compared, ran⟩ := bind_success ran
    change compare row.1 previous start = _ at compared
    by_cases less : order = .lt
    · simp only [less, ↓reduceIte] at ran compared
      exact List.isChain_cons_cons.mpr ⟨⟨start, next, compared⟩, ih ran⟩
    · simp only [less, ↓reduceIte] at ran
      cases ran

private theorem rebuild_success_chain {schedule : Schedule} {size : UInt64} {compare : KeyOrder}
    {rows : Rows α}
    (ran : (rebuild schedule size compare rows).run start = (.ok (), reached)) :
    (rows.map Prod.fst).toList.IsChain (ComparedLess compare) := by
  unfold rebuild at ran
  by_cases bound : rows.size < 2 ^ 32
  · simp only [bound, ↓reduceIte] at ran
    obtain ⟨_, _, _, ran⟩ := bind_success ran
    obtain ⟨_, _, _, ran⟩ := bind_success ran
    obtain ⟨_, _, _, ran⟩ := bind_success ran
    obtain ⟨_, _, _, ran⟩ := bind_success ran
    rw [Array.toList_map]
    cases listed : rows.toList with
    | nil => simp
    | cons first rest =>
      rw [listed] at ran
      exact validate_order_chain rest ran
  · simp only [bound, ↓reduceIte] at ran
    obtain ⟨_, _, rejected, _⟩ := bind_success ran
    cases rejected

theorem insert_success_chain {schedule : Schedule} {size : UInt64} {compare : KeyOrder}
    {rows : Rows α} {key : LedgerKey} {value : α} {start reached : Meter} {next : Rows α}
    (ran : (insert schedule size compare rows key value).run start = (.ok next, reached)) :
    (next.map Prod.fst).toList.IsChain (ComparedLess compare) := by
  unfold insert at ran
  obtain ⟨_, _, _, ran⟩ := bind_success ran
  obtain ⟨_, _, _, ran⟩ := bind_success ran
  obtain ⟨_, _, _, ran⟩ := bind_success ran
  split at ran <;> split at ran
  all_goals
    obtain ⟨_, _, _, ran⟩ := bind_success ran
    obtain ⟨accepted, _, rebuilt, done⟩ := bind_success ran
    cases accepted
    cases done
    exact rebuild_success_chain rebuilt

private theorem footprint_step_layout {schedule : Schedule} {effects : Effects}
    {rows next : Rows Bool} {item : LedgerKey × Bool}
    (equal : ∀ probe ∈ rows.map Prod.fst, ∀ meter,
      (effects.compare item.1 probe meter).1 = .ok .eq → probe = item.1)
    (ran : (addFootprint schedule effects rows item).run start = (.ok next, reached)) :
    (∀ candidate, candidate ∈ next.map Prod.fst ↔ candidate = item.1 ∨ candidate ∈ rows.map Prod.fst) ∧
      (next.map Prod.fst).toList.IsChain (ComparedLess effects.compare) := by
  rcases bind_success ran with ⟨_, _, _, inserted⟩
  exact ⟨insert_success_keys equal inserted, insert_success_chain inserted⟩

private theorem ledger_step_insert {schedule : Schedule} {effects : Effects}
    {rows next : Rows (Option Entry)} {item : LedgerKey × LedgerInput}
    (ran : (addLedger schedule effects ledgerNum rows item).run start = (.ok next, reached)) :
    ∃ slot beforeInsert, admitEntry item.1 ledgerNum item.2 = .ok slot ∧
      (insert schedule MapLookupMir.storageSize effects.compare rows item.1 slot).run beforeInsert =
        (.ok next, reached) := by
  rcases item with ⟨key, input⟩
  unfold addLedger at ran
  rcases bind_success ran with ⟨_, _, _, ran⟩
  have inserted {meter : Meter}
      (done : (do
        let slot ← adopt fun meter => (admitEntry key ledgerNum input, meter)
        insert schedule MapLookupMir.storageSize effects.compare rows key slot).run meter =
          (.ok next, reached)) :
      ∃ slot beforeInsert, admitEntry key ledgerNum input = .ok slot ∧
        (insert schedule MapLookupMir.storageSize effects.compare rows key slot).run beforeInsert =
          (.ok next, reached) := by
    rcases bind_success done with ⟨entry, beforeInsert, accepted, wrote⟩
    exact ⟨entry, beforeInsert, congrArg Prod.fst accepted, wrote⟩
  split at ran
  · rcases bind_success ran with ⟨_, _, _, ran⟩
    rcases bind_success ran with ⟨_, _, _, ran⟩
    rcases bind_success ran with ⟨_, _, _, ran⟩
    exact inserted ran
  · exact inserted ran

private theorem ledger_step_layout {schedule : Schedule} {effects : Effects}
    {rows next : Rows (Option Entry)} {item : LedgerKey × LedgerInput}
    (equal : ∀ probe ∈ rows.map Prod.fst, ∀ meter,
      (effects.compare item.1 probe meter).1 = .ok .eq → probe = item.1)
    (ran : (addLedger schedule effects ledgerNum rows item).run start = (.ok next, reached)) :
    (∀ candidate, candidate ∈ next.map Prod.fst ↔ candidate = item.1 ∨ candidate ∈ rows.map Prod.fst) ∧
      (next.map Prod.fst).toList.IsChain (ComparedLess effects.compare) := by
  obtain ⟨_, _, _, wrote⟩ := ledger_step_insert ran
  exact ⟨insert_success_keys equal wrote, insert_success_chain wrote⟩

private theorem folded_layout {compare : KeyOrder} {step : Rows α → LedgerKey × β → Step (Rows α)}
    {declared : List LedgerKey}
    (one : ∀ rows item start next reached, item.1 ∈ declared →
      (∀ key ∈ rows.map Prod.fst, key ∈ declared) →
      (step rows item).run start = (.ok next, reached) →
      (∀ key, key ∈ next.map Prod.fst ↔ key = item.1 ∨ key ∈ rows.map Prod.fst) ∧
      (next.map Prod.fst).toList.IsChain (ComparedLess compare))
    (items : List (LedgerKey × β)) (rows : Rows α)
    (itemKeys : ∀ item ∈ items, item.1 ∈ declared)
    (rowKeys : ∀ key ∈ rows.map Prod.fst, key ∈ declared)
    (ordered : (rows.map Prod.fst).toList.IsChain (ComparedLess compare))
    (ran : (items.foldlM step rows).run start = (.ok next, reached)) :
    (∀ key, key ∈ next.map Prod.fst ↔ key ∈ items.map Prod.fst ∨ key ∈ rows.map Prod.fst) ∧
      (next.map Prod.fst).toList.IsChain (ComparedLess compare) := by
  induction items generalizing rows start with
  | nil =>
    change (Except.ok rows, start) = _ at ran
    cases ran
    simpa using ordered
  | cons item rest ih =>
    rw [List.foldlM_cons] at ran
    obtain ⟨updated, intermediate, stepped, continued⟩ := bind_success ran
    have current := itemKeys item List.mem_cons_self
    obtain ⟨steppedKeys, steppedOrder⟩ := one rows item start updated intermediate current rowKeys stepped
    have updatedKeys : ∀ key ∈ updated.map Prod.fst, key ∈ declared := by
      intro key found
      rcases (steppedKeys key).mp found with rfl | earlier
      · exact current
      · exact rowKeys key earlier
    obtain ⟨remainingKeys, finalOrder⟩ := ih updated
      (fun row mem => itemKeys row (List.mem_cons_of_mem _ mem)) updatedKeys steppedOrder continued
    refine ⟨fun key => ?_, finalOrder⟩
    rw [remainingKeys key, steppedKeys key]
    simp only [List.map_cons, List.mem_cons]
    tauto

private theorem build_success_stages {schedule : Schedule} {effects : Effects}
    {readOnly readWrite : List LedgerKey} {inputs : List LedgerInput}
    {start reached : Meter} {admitted : Admitted}
    (ran : (build schedule effects ledgerNum readOnly readWrite inputs).run start =
      (.ok admitted, reached)) :
    ∃ afterFootprint,
      (buildFootprint schedule effects readOnly readWrite).run start = (.ok admitted.footprint, afterFootprint) ∧
      (readOnly ++ readWrite).length = inputs.length ∧
      (((readOnly ++ readWrite).zip inputs).foldlM (addLedger schedule effects ledgerNum) #[]).run afterFootprint =
        (.ok admitted.ledger, reached) ∧
      admitted.rentSizes = inputs.map (fun entry => entry.ttl.map (·.rentSize)) := by
  unfold build buildLedger at ran
  obtain ⟨footprint, afterFootprint, builtFootprint, ran⟩ := bind_success ran
  by_cases count : (readOnly ++ readWrite).length = inputs.length
  · simp only [count, ↓reduceIte] at ran
    obtain ⟨ledger, afterLedger, builtLedger, ran⟩ := bind_success ran
    change (Except.ok (⟨footprint, ledger, inputs.map (fun entry => entry.ttl.map (·.rentSize))⟩ :
      Admitted), afterLedger) = _ at ran
    cases ran
    exact ⟨afterFootprint, builtFootprint, count, builtLedger, rfl⟩
  · simp only [count, ↓reduceIte] at ran
    cases ran

/-- Sorting during admission preserves the provenance of each stored
ledger row. Its bytes and TTL come from the input paired with the same
declared key. Rent metadata stays in the submitted input order. -/
theorem build_success_inputs {schedule : Schedule} {effects : Effects}
    {readOnly readWrite : List LedgerKey} {inputs : List LedgerInput}
    {start reached : Meter} {admitted : Admitted}
    (ran : (build schedule effects ledgerNum readOnly readWrite inputs).run start =
      (.ok admitted, reached)) :
    (∀ row ∈ admitted.ledger, ∃ input : LedgerInput,
      (row.1, input) ∈ (readOnly ++ readWrite).zip inputs ∧
      admitEntry row.1 ledgerNum input = .ok row.2) ∧
    (∀ row ∈ admitted.footprint, (row.1 ∈ readWrite ∧ row.2 = true) ∨ (row.1 ∈ readOnly ∧ row.2 = false)) ∧
    admitted.rentSizes = inputs.map (fun entry => entry.ttl.map (·.rentSize)) := by
  obtain ⟨footprintEnd, footprint, _, ledger, rent⟩ := build_success_stages ran
  have ledgerRows := folded_row_origin
    (fun (item : LedgerKey × LedgerInput) (row : LedgerKey × Option Entry) =>
      item.1 = row.1 ∧ admitEntry item.1 ledgerNum item.2 = .ok row.2)
    (fun _ _ _ _ _ accepted row member => by
      obtain ⟨_, _, slot, inserted⟩ := ledger_step_insert accepted
      rcases insert_row_origin inserted member with rfl | earlier
      · exact .inl ⟨rfl, slot⟩
      · exact .inr earlier) _ #[] ledger
  have declaredRows := folded_row_origin (fun item row => row = item)
    (fun _ _ _ _ _ accepted row member => by
      obtain ⟨_, _, _, wrote⟩ := bind_success accepted
      exact insert_row_origin wrote member) _ #[] footprint
  refine ⟨?_, ?_, rent⟩
  · intro row member
    rcases (ledgerRows row member).resolve_right (by simp) with ⟨⟨key, input⟩, source, same, accepted⟩
    change key = row.1 at same
    exact ⟨input, by simpa [same] using source, by simpa [same] using accepted⟩
  · intro row member
    obtain ⟨_, source, rfl⟩ := (declaredRows row member).resolve_right (by simp)
    rcases List.mem_append.mp source with writable | readOnly
    · obtain ⟨_, found, rfl⟩ := List.mem_map.mp writable
      exact .inl ⟨found, rfl⟩
    · obtain ⟨_, found, rfl⟩ := List.mem_map.mp readOnly
      exact .inr ⟨found, rfl⟩

/-- On success both admission maps contain exactly the declared keys,
independent of insertion order or metering. Empty ledger values still
retain their declared keys. Both maps have witnessed strict comparisons
between consecutive keys. -/
theorem build_success_layout {schedule : Schedule} {effects : Effects}
    {readOnly readWrite : List LedgerKey} {inputs : List LedgerInput}
    {start reached : Meter} {admitted : Admitted}
    (equal : ∀ target ∈ readOnly ++ readWrite, ∀ probe ∈ readOnly ++ readWrite, ∀ meter,
      (effects.compare target probe meter).1 = .ok .eq → probe = target)
    (ran : (build schedule effects ledgerNum readOnly readWrite inputs).run start =
      (.ok admitted, reached)) :
    (∀ key,
      (key ∈ admitted.footprint.map Prod.fst ↔ key ∈ readOnly ++ readWrite) ∧
      (key ∈ admitted.ledger.map Prod.fst ↔ key ∈ readOnly ++ readWrite)) ∧
    (admitted.footprint.map Prod.fst).toList.IsChain (ComparedLess effects.compare) ∧
    (admitted.ledger.map Prod.fst).toList.IsChain (ComparedLess effects.compare) := by
  obtain ⟨_, builtFootprint, count, builtLedger, _⟩ := build_success_stages ran
  have footDeclared : ∀ item ∈ (readWrite.map (·, true)) ++ (readOnly.map (·, false)),
      item.1 ∈ readOnly ++ readWrite := by
    intro row member
    rcases List.mem_append.mp member with right | left
    · obtain ⟨key, present, rfl⟩ := List.mem_map.mp right
      exact List.mem_append.mpr (.inr present)
    · obtain ⟨key, present, rfl⟩ := List.mem_map.mp left
      exact List.mem_append.mpr (.inl present)
  have ledgerDeclared : ∀ item ∈ (readOnly ++ readWrite).zip inputs, item.1 ∈ readOnly ++ readWrite :=
    fun (key, entry) found => (List.of_mem_zip found).1
  obtain ⟨foot, footOrdered⟩ := folded_layout
    (fun _ item _ _ _ declared prior => footprint_step_layout
      (fun probe found => equal item.1 declared probe (prior probe found)))
    _ #[] footDeclared (by simp) (by simp) builtFootprint
  obtain ⟨data, dataOrdered⟩ := folded_layout
    (fun _ item _ _ _ declared prior => ledger_step_layout
      (fun probe found => equal item.1 declared probe (prior probe found)))
    _ #[] ledgerDeclared (by simp) (by simp) builtLedger
  refine ⟨fun key => ⟨?_, ?_⟩, footOrdered, dataOrdered⟩
  · simpa [List.map_append, List.map_map, Function.comp_def, or_comm] using foot key
  · simpa [List.map_fst_zip, count] using data key

/-- If the declared keys are distinct, each submitted pair reaches the
ledger map with its original lazy bytes and TTL. -/
theorem build_success_contains_distinct_input {schedule : Schedule} {effects : Effects}
    {readOnly readWrite : List LedgerKey} {inputs : List LedgerInput}
    {start reached : Meter} {admitted : Admitted}
    (distinct : (readOnly ++ readWrite).Nodup)
    (equal : ∀ target ∈ readOnly ++ readWrite, ∀ probe ∈ readOnly ++ readWrite, ∀ meter,
      (effects.compare target probe meter).1 = .ok .eq → probe = target)
    (ran : (build schedule effects ledgerNum readOnly readWrite inputs).run start = (.ok admitted, reached))
    (paired : (key, input) ∈ (readOnly ++ readWrite).zip inputs) :
    (key, input.encoded.map (fun bytes => (bytes, input.ttl.map (·.liveUntil)))) ∈ admitted.ledger := by
  let pairs := (readOnly ++ readWrite).zip inputs
  have count := (build_success_stages ran).choose_spec.2.1
  have pairKeys : (pairs.map Prod.fst).Nodup := by simpa [pairs, List.map_fst_zip, count] using distinct
  have present := ((build_success_layout equal ran).1 key).2.mpr (List.of_mem_zip paired).1
  obtain ⟨row, member, sameKey⟩ := Array.mem_map.mp present
  obtain ⟨source, sourcePair, accepted⟩ := (build_success_inputs ran).1 row member
  obtain ⟨i, hi, pairedAt⟩ := List.mem_iff_getElem.mp (show (key, input) ∈ pairs from paired)
  obtain ⟨j, hj, sourceAt⟩ := List.mem_iff_getElem.mp (show (row.1, source) ∈ pairs from sourcePair)
  have ih : i < (pairs.map Prod.fst).length := by simpa using hi
  have jh : j < (pairs.map Prod.fst).length := by simpa using hj
  have sameIndex := (pairKeys.getElem_inj (hi := ih) (hj := jh)).mp (by simpa [pairedAt, sourceAt] using sameKey.symm)
  subst j
  rw [pairedAt] at sourceAt
  have sameInput : input = source := congrArg Prod.snd sourceAt
  have payload := admit_entry_preserves_input _ _ _ accepted
  have exactRow : row = (key, input.encoded.map (fun bytes => (bytes, input.ttl.map (·.liveUntil)))) :=
    Prod.ext sameKey (by simpa [sameInput] using payload)
  exact exactRow ▸ member

end NativeStorageHas.StorageAdmission
