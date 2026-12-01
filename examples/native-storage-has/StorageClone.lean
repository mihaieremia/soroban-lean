import NativeStorageHas.LazyEntry
import SorobanLean.Host.ContractDataXdr

namespace NativeStorageHas.StorageClone

open SorobanLean.Host SorobanLean.Host.Budget
open NativeStorageHas.Code.host.error (HostError)
open NativeStorageHas.Code.stellar_xdr.generated.ledger_key (LedgerKey)
open StorageAdmission (Step)

private def charge (schedule : Schedule) (kind : CostType) (bytes : UInt64) : Step Unit :=
  ExceptT.mk fun meter =>
    let (result, charged) := bulkCharge schedule meter kind KeyAllocationMir.iterations (some bytes)
    (result.mapError MapLookup.meterError, charged)

def copyCharge (schedule : Schedule) (bytes : UInt64) (meter : Meter) :
    Except MeterError Unit × Meter :=
  bulkCharge schedule meter MapLookupMir.kind KeyAllocationMir.iterations (some bytes)

private def copy (schedule : Schedule) (bytes : UInt64) : Step Unit :=
  charge schedule MapLookupMir.kind bytes

private def cloneBuffer (schedule : Schedule) (elementSize : UInt64) (length : Nat) : Step Unit := do
  let bytes := satMul elementSize (UInt64.ofNat length)
  charge schedule KeyAllocationMir.kind bytes
  copy schedule bytes

mutual
  /-- Charge the dynamic payload of a decoded ScVal after its shallow copy.
  The depth guard belongs to each ScVal, including scalar leaves. -/
  def substructure (schedule : Schedule) (depth : Nat) (value : RuntimeVal) : Step Unit :=
    match depth with
    | 0 => throw ScValCompare.depthError
    | childDepth + 1 =>
      match value with
      | .vector items => do
        cloneBuffer schedule MapLookupMir.sizeScVal items.length
        cloneItems schedule childDepth items
      | .map entries => do
        cloneBuffer schedule MapLookupMir.sizeScMapEntry entries.length
        cloneEntries schedule childDepth entries
      | .bytes bytes | .string bytes | .symbol bytes | .executableTag bytes =>
        cloneBuffer schedule 1 bytes.size
      | _ => pure ()
  termination_by sizeOf value
  decreasing_by all_goals simp

  private def cloneItems (schedule : Schedule) (depth : Nat) : List RuntimeVal → Step Unit
    | [] => pure ()
    | item :: more => do
      substructure schedule depth item
      cloneItems schedule depth more
  termination_by values => sizeOf values
  decreasing_by all_goals first | (simp_wf; done) | (simp_wf; omega)

  private def cloneEntries (schedule : Schedule) (depth : Nat) : List (RuntimeVal × RuntimeVal) → Step Unit
    | [] => pure ()
    | (key, value) :: more => do
      substructure schedule depth key
      substructure schedule depth value
      cloneEntries schedule depth more
  termination_by entries => sizeOf entries
  decreasing_by all_goals first | (simp_wf; done) | (simp_wf; omega)
end

private def keyScValSubstructure (schedule : Schedule) (depth : Nat) :
    ScValCompare.KeyScVal → Step Unit
  | .guest value => substructure schedule depth value
  | .instanceMarker | .nonce _ =>
    if depth = 0 then throw ScValCompare.depthError else pure ()

def ledgerKeySubstructure (schedule : Schedule) (depth : Nat) : LedgerKey → Option (Step Unit)
  | .ContractData data =>
    (ScValCompare.decodeKeyScVal data.key).map (keyScValSubstructure schedule depth)
  | .Account _ | .Trustline _ | .ContractCode _ => some (pure ())
  | _ => some (throw ⟨8, 7⟩)

/-- LedgerKey::metered_clone charges the whole shallow key once. Only
ContractData may reach dynamic substructure work. The native projection
covers ScVal encodings outside the represented reader. -/
def cloneLedgerKey (schedule : Schedule) (depth : Nat) (remaining : LedgerKey → Step Unit)
    (key : LedgerKey) : Step Unit :=
  match ledgerKeySubstructure schedule depth key with
  | some rest => do
    copy schedule AdmissionMir.ledgerKeySize
    rest
  | none => remaining key

def ledgerKeyEffects (schedule : Schedule) (depth : Nat) (effects : StorageAdmission.Effects) :
    StorageAdmission.Effects :=
  { effects with cloneKey := cloneLedgerKey schedule depth effects.cloneKey }

theorem ledger_key_header_failure_precedes_substructure
    {failure : MeterError}
    (decoded : ledgerKeySubstructure schedule depth key = some remainingCharges)
    (failed : copyCharge schedule AdmissionMir.ledgerKeySize meter = (.error failure, reached)) :
    (cloneLedgerKey schedule depth remaining key).run meter =
      (.error (MapLookup.meterError failure), reached) := by
  change bulkCharge schedule meter MapLookupMir.kind KeyAllocationMir.iterations
    (some AdmissionMir.ledgerKeySize) = _ at failed
  simp [cloneLedgerKey, decoded, copy, charge, Bind.bind, ExceptT.bind, ExceptT.bindCont,
    ExceptT.run, ExceptT.mk, StateT.bind, StateT.pure, Pure.pure, failed, Except.mapError]

theorem fixed_ledger_key_clone_charges_header
    (fixed : MapLookup.fixedLedgerKey key = true) :
    (cloneLedgerKey schedule depth remaining key).run meter =
      let (status, reached) := copyCharge schedule AdmissionMir.ledgerKeySize meter
      (status.mapError MapLookup.meterError, reached) := by
  cases key <;> simp only [MapLookup.fixedLedgerKey, Bool.false_eq_true] at fixed
  all_goals
    rcases charged : copyCharge schedule AdmissionMir.ledgerKeySize meter with ⟨status, reached⟩
    change bulkCharge schedule meter MapLookupMir.kind KeyAllocationMir.iterations
      (some AdmissionMir.ledgerKeySize) = _ at charged
    cases status <;> simp [cloneLedgerKey, ledgerKeySubstructure, copy, charge,
      Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, StateT.bind, StateT.pure,
      Pure.pure, ExceptT.pure, charged, Except.mapError]

theorem contract_data_ledger_key_clone_uses_scval
    (decoded : ScValCompare.decodeKeyScVal data.key = some value)
    (copied : copyCharge schedule AdmissionMir.ledgerKeySize meter = (.ok (), reached)) :
    (cloneLedgerKey schedule depth remaining (.ContractData data)).run meter =
      (keyScValSubstructure schedule depth value).run reached := by
  change bulkCharge schedule meter MapLookupMir.kind KeyAllocationMir.iterations
    (some AdmissionMir.ledgerKeySize) = _ at copied
  simp [cloneLedgerKey, ledgerKeySubstructure, decoded, copy, charge, Bind.bind, ExceptT.bind,
    ExceptT.bindCont, ExceptT.run, ExceptT.mk, StateT.bind, copied, Except.mapError]

/-- In the first-read key check the Host clones the address and then the
key ScVal, whose nested vectors, maps and byte buffers are charged. -/
def clonePersistentKey (schedule : Schedule) (depth : Nat)
    (entry : ContractDataXdr.PersistentEntry) (meter : Meter) : Except HostError Unit × Meter :=
  (do
    copy schedule MapLookupMir.addressSize
    copy schedule MapLookupMir.sizeScVal
    substructure schedule depth entry.key : Step Unit).run meter

/-- Cloning a persistent ContractData ledger entry copies the fixed
ledger-entry footprint, then charges value substructure before key
substructure. Address and extension are already included in the copy. -/
def clonePersistentEntry (schedule : Schedule) (depth : Nat)
    (entry : ContractDataXdr.PersistentEntry) (meter : Meter) : Except HostError Unit × Meter :=
  (do
    copy schedule LazyEntryMir.entrySize
    substructure schedule depth entry.value
    substructure schedule depth entry.key : Step Unit).run meter

theorem key_address_copy_failure_precedes_scval
    {failure : MeterError}
    (failed : copyCharge schedule MapLookupMir.addressSize meter = (.error failure, charged)) :
    clonePersistentKey schedule depth entry meter = (.error (MapLookup.meterError failure), charged) := by
  change bulkCharge schedule meter MapLookupMir.kind KeyAllocationMir.iterations
    (some MapLookupMir.addressSize) = _ at failed
  simp [clonePersistentKey, copy, charge, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run,
    ExceptT.mk, StateT.bind, StateT.pure, Pure.pure, failed, Except.mapError]

theorem entry_copy_failure_precedes_substructure
    {failure : MeterError}
    (failed : copyCharge schedule LazyEntryMir.entrySize meter = (.error failure, charged)) :
    clonePersistentEntry schedule depth entry meter = (.error (MapLookup.meterError failure), charged) := by
  change bulkCharge schedule meter MapLookupMir.kind KeyAllocationMir.iterations
    (some LazyEntryMir.entrySize) = _ at failed
  simp [clonePersistentEntry, copy, charge, Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run,
    ExceptT.mk, StateT.bind, StateT.pure, Pure.pure, failed, Except.mapError]

end NativeStorageHas.StorageClone
