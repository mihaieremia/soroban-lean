import NativeInvokePublication.FixtureBytes
import SorobanLean.Host.GuestLedger
import SorobanLean.ProofAudit
import SorobanLean.Wasm.Artifact

namespace NativeInvokePublication.FixtureModel

open SorobanLean Host Wasm

private def contractId : Auth.ContractId :=
  0x0101010101010101010101010101010101010101010101010101010101010101

private def source : SourceAccountAuth.Account :=
  0x0202020202020202020202020202020202020202020202020202020202020202

private def writtenSlot : Storage.Slot Auth.ContractId RuntimeVal := ⟨contractId, .persistent, .u32 7⟩

private def context : GuestLedger.Context :=
  { storage := { currentContract := contractId
                 footprint := fun slot => if slot = writtenSlot then some .readWrite else none
                 temporaryMinLiveUntil := 115
                 persistentMinLiveUntil := 115 }
    time := ⟨100, 4195⟩
    source }

inductive Outcome where
  | returned (value : RuntimeVal)
  | failed (error : Trap)

structure Observation where
  result : Outcome
  written : Option RuntimeVal
  events : List GuestEvents.ContractEvent

/-- The native probe starts with an absent writable entry in each call.
This checks the matching guest-level projection for the exact same Wasm. -/
def observe (wasm : Module) (exportName : String) : Observation :=
  let initial : GuestLedger.LedgerState := { store := fun _ => none }
  let (result, next) := Transaction.step
    (GuestLedger.runExportWithEvents wasm context 100) initial ⟨exportName, [], []⟩
  match result with
  | .ok receipt => ⟨.returned receipt.value, Storage.valueAt next.store writtenSlot, receipt.events.toList⟩
  | .error error => ⟨.failed error, Storage.valueAt next.store writtenSlot, []⟩

private def committed : Observation :=
  ⟨.returned (.u32 42), some (.u32 42), [⟨contractId, [], .u32 42, false⟩]⟩

private def rejected : Observation := ⟨.failed (.hostError 0 55), none, []⟩

private def fixture : Module :=
  match Binary.decode FixtureBytes.bytes with
  | .ok wasm => wasm
  | .error _ => {}

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
set_option cbv.maxSteps 4000000 in
theorem exact_fixture_outcomes : Artifact.Satisfies FixtureBytes.bytes 30
    (fun wasm => observe wasm "commit" = committed ∧ observe wasm "reject" = rejected) := by
  refine ⟨⟨fixture, ⟨30, 0⟩, by cbv, by cbv, by cbv⟩, ?_⟩
  constructor <;> cbv

end NativeInvokePublication.FixtureModel

#audit_soroban_artifact_theorem NativeInvokePublication.FixtureModel.exact_fixture_outcomes for NativeInvokePublication.FixtureBytes.bytes
