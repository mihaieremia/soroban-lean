import TokenVault.Artifact
import TokenVault.Token
import SorobanLean.Host.LinkedArtifact
import SorobanLean.Wasm.Quote

namespace TokenVault

open SorobanLean.Host
open SorobanLean.Wasm

private def vaultId : Auth.ContractId :=
  0x857d895eae307c8825b5b132db6d497c101b952a623f77ddaac19058f26255f6
private def tokenId : Auth.ContractId :=
  0x4b8d7ff5338b59e07035d7d46b0b0c2147193e1b90f5bd77720e34bd3ca72a00
private def sourceAccount : SourceAccountAuth.Account :=
  0x0101010101010101010101010101010101010101010101010101010101010101
private def owner : RuntimeVal := .address sourceAccount
private def vault : RuntimeVal := .contractAddress vaultId
private def token : RuntimeVal := .contractAddress tokenId

private def storageContext (id : α) : Storage.Context α κ :=
  { currentContract := id, footprint := fun _ => some .readWrite,
    temporaryMinLiveUntil := 15, persistentMinLiveUntil := 4095 }

private def context : GuestLedger.Context :=
  { storage := storageContext vaultId, ttlContext := storageContext (), source := sourceAccount }

private def putLifecycle (state : ContractTtl.State) (key : ContractTtl.Key)
    (value : ContractTtl.Payload) : ContractTtl.State :=
  Storage.updateSlot state (ContractTtl.slot key) (some ⟨value, some 4095⟩)

private def balanceSlot (who : RuntimeVal) : Storage.Slot Auth.ContractId RuntimeVal :=
  ⟨tokenId, .persistent, who⟩

private def sharesSlot : Storage.Slot Auth.ContractId RuntimeVal := ⟨vaultId, .persistent, owner⟩

private def initial (vaultCode tokenCode : ContractTtl.Hash) : GuestLedger.LedgerState :=
  let lifecycle := putLifecycle (fun _ => none) (.instance vaultId) (.instance (.wasm vaultCode))
  let lifecycle := putLifecycle lifecycle (.code vaultCode) .wasmCode
  let lifecycle := putLifecycle lifecycle (.instance tokenId) (.instance (.wasm tokenCode))
  let lifecycle := putLifecycle lifecycle (.code tokenCode) .wasmCode
  let store := Storage.updateSlot (fun _ => none) (balanceSlot owner) (some ⟨.u32 100, some 4095⟩)
  let store := Storage.updateSlot store (balanceSlot vault) (some ⟨.u32 10, some 4095⟩)
  let store := Storage.updateSlot store sharesSlot (some ⟨.u32 10, some 4095⟩)
  { store, contractTtl := lifecycle }

private def request (name : String) (amount : BitVec 32) (withTransferGrant : Bool) :
    GuestLedger.Request :=
  let args := [owner, token, .u32 amount]
  let transfer : Auth.Tree RuntimeVal :=
    .node ⟨tokenId, "transfer", [owner, vault, .u32 amount]⟩ []
  ⟨name, args, [.node ⟨vaultId, name, args⟩ (if withTransferGrant then [transfer] else [])]⟩

inductive Outcome where
  | returned (value : RuntimeVal)
  | failed (trap : Trap)
  deriving DecidableEq, Repr

structure Observation where
  result : Outcome
  ownerTokens : Option RuntimeVal
  vaultTokens : Option RuntimeVal
  ownerShares : Option RuntimeVal
  deriving DecidableEq, Repr

private def observe (registry : LinkedLedger.Registry 30) (ledger : GuestLedger.LedgerState)
    (request : GuestLedger.Request) : Observation × GuestLedger.LedgerState :=
  let (result, next) := Transaction.step (LinkedLedger.runExport registry context 250 2) ledger request
  let outcome := match result with
    | .ok invocation => .returned invocation.value
    | .error trap => .failed trap
  (⟨outcome, Storage.valueAt next.store (balanceSlot owner),
    Storage.valueAt next.store (balanceSlot vault), Storage.valueAt next.store sharesSlot⟩, next)

def observations (registry : LinkedLedger.Registry 30) : List Observation :=
  match registry with
  | [vaultCode, tokenCode] =>
    let ledger := initial vaultCode.hash tokenCode.hash
    let (deposit, funded) := observe registry ledger (request "deposit" 25 true)
    let (denied, funded) := observe registry funded (request "deposit" 5 false)
    let (aborted, funded) := observe registry funded (request "abort" 5 true)
    let (withdraw, _) := observe registry funded (request "withdraw" 7 false)
    [deposit, denied, aborted, withdraw]
  | _ => []

private def observed (result : Outcome) (ownerTokens vaultTokens ownerShares : BitVec 32) :
    Observation :=
  ⟨result, some (.u32 ownerTokens), some (.u32 vaultTokens), some (.u32 ownerShares)⟩

def expected : List Observation :=
  [observed (.returned .void) 75 35 35,
   observed (.failed (.hostError 9 6)) 75 35 35,
   observed (.failed (.hostError 0 43)) 75 35 35,
   observed (.returned .void) 82 28 28]

section Replay

set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option cbv.maxSteps 4000000

def_wasm_module vaultCore for TokenVault.Artifact.bytes
def_wasm_module tokenCore for TokenVault.Token.bytes

private theorem vaultDecoded : Binary.decode TokenVault.Artifact.bytes = .ok vaultCore := by cbv
private theorem tokenDecoded : Binary.decode TokenVault.Token.bytes = .ok tokenCore := by cbv
private theorem vaultValidated : Validate.validate vaultCore = .ok () := by cbv
private theorem tokenValidated : Validate.validate tokenCore = .ok () := by cbv
private theorem vaultCompatible : SorobanMeta.check vaultCore 30 = .ok ⟨30, 0⟩ := by cbv
private theorem tokenCompatible : SorobanMeta.check tokenCore 30 = .ok ⟨30, 0⟩ := by cbv

private theorem vaultHash : LinkedLedger.codeHash TokenVault.Artifact.bytes =
    0x23a83229aceb31bb3e441ae73a38365bafc38dbd02554e1e3044618f8668ae95 := by
  rfl

private theorem tokenHash : LinkedLedger.codeHash TokenVault.Token.bytes =
    0x993c1c4eb13d767b8ed1505dd4284e41981578f5949c7f86a83475a863713bbc := by
  rfl

private noncomputable def checkedVault : LinkedLedger.Artifact 30 :=
  ⟨TokenVault.Artifact.bytes, ⟨vaultCore, ⟨30, 0⟩, vaultDecoded, vaultValidated, vaultCompatible⟩,
    _, vaultHash.symm⟩

private noncomputable def checkedToken : LinkedLedger.Artifact 30 :=
  ⟨TokenVault.Token.bytes, ⟨tokenCore, ⟨30, 0⟩, tokenDecoded, tokenValidated, tokenCompatible⟩,
    _, tokenHash.symm⟩

private theorem replayed : observations [checkedVault, checkedToken] = expected := by
  decide +kernel

/-- Exact artifacts preserve the specified accounting at each step of the fixture. -/
theorem deposit_and_withdraw :
    LinkedArtifact.Satisfies [TokenVault.Artifact.bytes, TokenVault.Token.bytes] 30
      (fun registry => observations registry = expected) :=
  LinkedArtifact.satisfies_of_registry [checkedVault, checkedToken] rfl replayed

end Replay

end TokenVault
