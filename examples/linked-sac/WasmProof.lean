import NativeSac.Artifact
import SorobanLean.Host.LinkedLedger
import SorobanLean.Wasm.Artifact
import SorobanLean.Wasm.Quote

namespace NativeSac

open SorobanLean.Host SorobanLean.Wasm

private def account : BitVec 256 :=
  0x0101010101010101010101010101010101010101010101010101010101010101
private def recipientAccount : BitVec 256 :=
  0x0202020202020202020202020202020202020202020202020202020202020202
private def callerId : Auth.ContractId :=
  0x857d895eae307c8825b5b132db6d497c101b952a623f77ddaac19058f26255f6
private def assetId : Auth.ContractId :=
  0x7be741392a6f2928aadb2e9cf26b48125b1fcabb7c1058f09247979f25a853be

private def storage (currentContract : α) : Storage.Context α κ :=
  { currentContract, footprint := fun _ => some .readWrite,
    temporaryMinLiveUntil := 15, persistentMinLiveUntil := 4095 }

private def context : GuestLedger.Context :=
  { storage := storage callerId, ttlContext := storage (), source := account,
    classic := some { footprint := fun _ => some .readWrite, baseReserve := 10 } }

private def initial (hash : ContractTtl.Hash) : GuestLedger.LedgerState :=
  let lifecycle := [(ContractTtl.Key.instance callerId, ContractTtl.Payload.instance (.wasm hash)),
    (.code hash, .wasmCode), (.instance assetId, .instance .stellarAsset)].foldl
      (fun state (key, value) => Storage.updateSlot state
        (ContractTtl.slot key) (some ⟨value, some 4095⟩)) (fun _ => none)
  let store := (SacMetadata.initialData .native).foldl
    (fun state (key, value) => Storage.updateSlot state ⟨assetId, .instance, key⟩
      (some ⟨value, none⟩)) (fun _ => none)
  let classic := (({} : SacClassic.State).putAccount account { balance := 1000 })
    |>.putAccount recipientAccount { balance := 200 }
  ⟨store, lifecycle, classic⟩

private def owner : RuntimeVal := .address account
private def other : RuntimeVal := .address recipientAccount
private def caller : RuntimeVal := .contractAddress callerId

private def request (name : String) (sender destination : RuntimeVal) (quantity : Int) :
    GuestLedger.Request :=
  let movement := [sender, destination, StellarAsset.intValue quantity]
  let args := .contractAddress assetId :: movement
  let child : Auth.Tree RuntimeVal := .node ⟨assetId, "transfer", movement⟩ []
  let grants := if name = "pay" then [.node ⟨callerId, name, args⟩ [child]]
    else if sender = owner then [child] else []
  ⟨name, args, grants⟩

inductive Outcome where
  | returned (value : RuntimeVal)
  | failed (trap : Trap)
  deriving DecidableEq, Repr

structure Observation where
  result : Outcome
  senderBalance : Option Int
  recipientBalance : Option Int
  contractBalance : Option Int
  events : List GuestEvents.ContractEvent
  deriving DecidableEq, Repr

private def observe (artifact : LinkedLedger.Artifact 30) (ledger : GuestLedger.LedgerState)
    (request : GuestLedger.Request) : Observation × GuestLedger.LedgerState :=
  let (result, next) := Transaction.step (LinkedLedger.runExport [artifact] context 220 2) ledger request
  let (outcome, events) := match result with
    | .ok invocation => (Outcome.returned invocation.value, invocation.events.toList)
    | .error trap => (Outcome.failed trap, [])
  let balance := match SacContractBalance.read (storage assetId)
      (GuestLedger.startStorageFrame next.store) callerId with
    | .ok (some entry) => some entry.amount
    | .ok none => some 0
    | .error _ => none
  (⟨outcome, (next.classic.accounts account).map (·.balance),
    (next.classic.accounts recipientAccount).map (·.balance), balance, events⟩, next)

def observations (artifact : LinkedLedger.Artifact 30) : List Observation :=
  let (deposit, ledger) := observe artifact (initial artifact.hash) (request "pay" owner caller 30)
  let (withdraw, ledger) := observe artifact ledger (request "transfer" caller other 7)
  let (aborted, _) := observe artifact ledger (request "abort" owner caller 5)
  [deposit, withdraw, aborted]

private def event (sender destination : RuntimeVal) (quantity : Int) : GuestEvents.ContractEvent :=
  ⟨assetId, [.symbol "transfer".toUTF8, sender, destination, .string "native".toUTF8],
    StellarAsset.intValue quantity, false⟩

def expected : List Observation :=
  [⟨.returned .void, some 970, some 200, some 30, [event owner caller 30]⟩,
   ⟨.returned .void, some 970, some 207, some 23, [event caller other 7]⟩,
   ⟨.failed (.hostError 0 43), some 970, some 207, some 23, []⟩]

section Replay

set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option cbv.maxSteps 4000000

def_wasm_module callerCore for NativeSac.Artifact.bytes

private theorem decoded : Binary.decode NativeSac.Artifact.bytes = .ok callerCore := by cbv
private theorem validated : Validate.validate callerCore = .ok () := by cbv
private theorem compatible : SorobanMeta.check callerCore 30 = .ok ⟨30, 0⟩ := by cbv
private theorem digest : LinkedLedger.codeHash NativeSac.Artifact.bytes =
    0xe865ce5f1d1dd63c68285469fe518c3afa0e5fa6519daefe26601df19bbe316a := by rfl

private noncomputable def checked : LinkedLedger.Artifact 30 :=
  ⟨NativeSac.Artifact.bytes, ⟨callerCore, ⟨30, 0⟩, decoded, validated, compatible⟩, _, digest.symm⟩

private theorem replayed : observations checked = expected := by
  decide +kernel

/-- The exact Wasm caller makes these XLM transfers through the native SAC model. -/
theorem xlm_trace : SorobanLean.Wasm.Artifact.Satisfies NativeSac.Artifact.bytes 30
    (fun core => ∃ artifact : LinkedLedger.Artifact 30,
      artifact.bytes = NativeSac.Artifact.bytes ∧ artifact.loaded.core = core ∧
        observations artifact = expected) :=
  ⟨checked.loaded, checked, rfl, rfl, replayed⟩

end Replay

end NativeSac
