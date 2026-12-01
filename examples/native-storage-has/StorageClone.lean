import NativeStorageHas.LazyEntry
import SorobanLean.Host.ContractDataXdr

namespace NativeStorageHas.StorageClone

open SorobanLean.Host SorobanLean.Host.Budget
open NativeStorageHas.Code.host.error (HostError)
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
