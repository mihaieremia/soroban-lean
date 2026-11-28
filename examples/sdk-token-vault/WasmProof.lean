import SdkTokenVault.Artifact
import SdkTokenVault.Token
import SorobanLean.Host.LinkedArtifact
import SorobanLean.Wasm.Quote

namespace SdkTokenVault

open SorobanLean.Host
open SorobanLean.Wasm

private def vaultId : Auth.ContractId :=
  0x857d895eae307c8825b5b132db6d497c101b952a623f77ddaac19058f26255f6
private def tokenId : Auth.ContractId :=
  0x4b8d7ff5338b59e07035d7d46b0b0c2147193e1b90f5bd77720e34bd3ca72a00
private def sourceAccount : SourceAccountAuth.Account :=
  0x0101010101010101010101010101010101010101010101010101010101010101
private def donor : RuntimeVal := .address sourceAccount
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

private def receiptSlot : Storage.Slot Auth.ContractId RuntimeVal := ⟨vaultId, .persistent, donor⟩

private def initial (vaultCode tokenCode : ContractTtl.Hash) (receipt : BitVec 32 := 7) :
    GuestLedger.LedgerState :=
  let lifecycle := putLifecycle (fun _ => none) (.instance vaultId) (.instance (.wasm vaultCode))
  let lifecycle := putLifecycle lifecycle (.code vaultCode) .wasmCode
  let lifecycle := putLifecycle lifecycle (.instance tokenId) (.instance (.wasm tokenCode))
  let lifecycle := putLifecycle lifecycle (.code tokenCode) .wasmCode
  let store := Storage.updateSlot (fun _ => none) (balanceSlot donor) (some ⟨.u32 100, some 4095⟩)
  let store := Storage.updateSlot store (balanceSlot vault) (some ⟨.u32 10, some 4095⟩)
  let store := Storage.updateSlot store receiptSlot (some ⟨.u32 receipt, some 4095⟩)
  { store, contractTtl := lifecycle }

private def request (amount : BitVec 32) (abort withTransferGrant : Bool) : GuestLedger.Request :=
  let args := [token, donor, .u32 amount, .bool abort]
  let transfer : Auth.Tree RuntimeVal :=
    .node ⟨tokenId, "transfer", [donor, vault, .u32 amount]⟩ []
  ⟨"deposit", args,
    [.node ⟨vaultId, "deposit", args⟩ (if withTransferGrant then [transfer] else [])]⟩

inductive Outcome where
  | returned (value : RuntimeVal)
  | failed (trap : Trap)
  deriving DecidableEq, Repr

structure Observation where
  result : Outcome
  donorTokens : Option RuntimeVal
  vaultTokens : Option RuntimeVal
  donorReceipt : Option RuntimeVal
  deriving DecidableEq, Repr

private def runDeposit (registry : LinkedLedger.Registry 30) :=
  LinkedLedger.runExport registry context 1000 2

private def observe (registry : LinkedLedger.Registry 30) (ledger : GuestLedger.LedgerState)
    (request : GuestLedger.Request) : Observation :=
  let (result, next) := Transaction.step (runDeposit registry) ledger request
  let outcome := match result with
    | .ok invocation => .returned invocation.value
    | .error trap => .failed trap
  ⟨outcome, Storage.valueAt next.store (balanceSlot donor),
    Storage.valueAt next.store (balanceSlot vault), Storage.valueAt next.store receiptSlot⟩

private def observed (result : Outcome) (donorTokens vaultTokens donorReceipt : BitVec 32) :
    Observation :=
  ⟨result, some (.u32 donorTokens), some (.u32 vaultTokens), some (.u32 donorReceipt)⟩

def depositRollbacks (registry : LinkedLedger.Registry 30) (amount : BitVec 32) : Prop :=
  match registry with
  | [vaultCode, tokenCode] =>
    let ledger := initial vaultCode.hash tokenCode.hash
    Transaction.step (runDeposit registry) ledger (request amount false false) =
      (.error (.hostError 9 6), ledger) ∧
    Transaction.step (runDeposit registry) ledger (request amount true true) =
      (.error (.hostError 0 43), ledger)
  | _ => False

def receiptOverflowRollback (registry : LinkedLedger.Registry 30) : Prop :=
  match registry with
  | [vaultCode, tokenCode] =>
    let ledger := initial vaultCode.hash tokenCode.hash 4294967295#32
    Transaction.step (runDeposit registry) ledger (request 1 false true) =
      (.error (.hostError 1 6), ledger)
  | _ => False

def depositChecks (registry : LinkedLedger.Registry 30) : Prop :=
  match registry with
  | [vaultCode, tokenCode] =>
    let ledger := initial vaultCode.hash tokenCode.hash
    observe registry ledger (request 25 false true) = observed (.returned .void) 75 35 32 ∧
    depositRollbacks registry 25
  | _ => False

def depositAccounting (registry : LinkedLedger.Registry 30) (amount receipt : BitVec 32) : Prop :=
  match registry with
  | [vaultCode, tokenCode] =>
    let ledger := initial vaultCode.hash tokenCode.hash
    observe registry ledger (request amount false true) =
      observed (.returned .void) (100 - amount) (10 + amount) receipt
  | _ => False

def depositBalances (registry : LinkedLedger.Registry 30) (amount : BitVec 32) : Prop :=
  depositAccounting registry amount (7 + amount)

section Replay

set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option cbv.maxSteps 4000000

def_wasm_module vaultCore for SdkTokenVault.Artifact.bytes
def_wasm_module tokenCore for SdkTokenVault.Token.bytes

private theorem vaultDecoded : Binary.decode SdkTokenVault.Artifact.bytes = .ok vaultCore := by cbv
private theorem tokenDecoded : Binary.decode SdkTokenVault.Token.bytes = .ok tokenCore := by cbv
private theorem vaultValidated : Validate.validate vaultCore = .ok () := by cbv
private theorem tokenValidated : Validate.validate tokenCore = .ok () := by cbv
private theorem vaultCompatible : SorobanMeta.check vaultCore 30 = .ok ⟨29, 0⟩ := by cbv
private theorem tokenCompatible : SorobanMeta.check tokenCore 30 = .ok ⟨29, 0⟩ := by cbv

private theorem vaultHash : LinkedLedger.codeHash SdkTokenVault.Artifact.bytes =
    0x4d072835f4852068da0bbc560c085a417c0b2314ced784ce0e8d8e48128f8575 := by decide +kernel

private theorem tokenHash : LinkedLedger.codeHash SdkTokenVault.Token.bytes =
    0x888bbc469a92b506bde60908262f28bcf4b52569928085fe671ffc5c9bc63855 := by decide +kernel

private noncomputable def checkedVault : LinkedLedger.Artifact 30 :=
  ⟨SdkTokenVault.Artifact.bytes, ⟨vaultCore, ⟨29, 0⟩, vaultDecoded, vaultValidated, vaultCompatible⟩,
    _, vaultHash.symm⟩

private noncomputable def checkedToken : LinkedLedger.Artifact 30 :=
  ⟨SdkTokenVault.Token.bytes, ⟨tokenCore, ⟨29, 0⟩, tokenDecoded, tokenValidated, tokenCompatible⟩,
    _, tokenHash.symm⟩

private def failure : Except Trap α → Option Trap
  | .error trap => some trap
  | .ok _ => none

private theorem failed {result : Except Trap α} {trap : Trap}
    (witness : failure result = some trap) : result = .error trap := by
  cases result <;> simp_all [failure]

private theorem checkedAmount (property : BitVec 32 → Prop) [DecidablePred property]
    (checked : (List.range 101).all (fun n => decide (property (BitVec.ofNat 32 n))) = true)
    (amount : BitVec 32) (withinBalance : amount.toNat ≤ 100) : property amount := by
  have member : amount.toNat ∈ List.range 101 := List.mem_range.mpr (by omega)
  have confirmed := of_decide_eq_true (List.all_eq_true.mp checked amount.toNat member)
  simpa using confirmed

private def rejectionOutcomes (registry : LinkedLedger.Registry 30) (amount : BitVec 32) : Prop :=
  match registry with
  | [vaultCode, tokenCode] =>
    let ledger := initial vaultCode.hash tokenCode.hash
    failure (runDeposit registry ledger (request amount false false)) = some (.hostError 9 6) ∧
    failure (runDeposit registry ledger (request amount true true)) = some (.hostError 0 43)
  | _ => False

private instance (registry : LinkedLedger.Registry 30) (amount : BitVec 32) :
    Decidable (rejectionOutcomes registry amount) := by
  unfold rejectionOutcomes
  split <;> infer_instance

private theorem allRejectionsChecked :
    (List.range 101).all
      (fun n => decide (rejectionOutcomes [checkedVault, checkedToken] (BitVec.ofNat 32 n))) = true := by
  decide +kernel

private theorem rollsBack {registry : LinkedLedger.Registry 30} {ledger : GuestLedger.LedgerState}
    {request : GuestLedger.Request} {trap : Trap}
    (error : failure (runDeposit registry ledger request) = some trap) :
    Transaction.step (runDeposit registry) ledger request = (.error trap, ledger) :=
  LinkedLedger.failed_export_rolls_back registry context 1000 2 ledger request trap (failed error)

private theorem boundedRollbacks (amount : BitVec 32) (withinBalance : amount.toNat ≤ 100) :
    depositRollbacks [checkedVault, checkedToken] amount := by
  have errors := checkedAmount _ allRejectionsChecked amount withinBalance
  change _ ∧ _ at errors
  change _ ∧ _
  exact ⟨rollsBack errors.1, rollsBack errors.2⟩

private theorem replayed : depositChecks [checkedVault, checkedToken] := by
  change _ ∧ _
  exact ⟨by decide +kernel, boundedRollbacks 25 (by decide)⟩

/-- The 25-unit deposit succeeds with nested authorization and rolls back on either rejection. -/
theorem deposit_and_rollback :
    LinkedArtifact.Satisfies [SdkTokenVault.Artifact.bytes, SdkTokenVault.Token.bytes] 30
      depositChecks :=
  LinkedArtifact.satisfies_of_registry [checkedVault, checkedToken] rfl replayed

/-- Every in-range rejected deposit preserves the complete ledger. An error returns
    no invocation and therefore no committed event buffer. -/
theorem deposit_rollbacks :
    LinkedArtifact.Satisfies [SdkTokenVault.Artifact.bytes, SdkTokenVault.Token.bytes] 30
      (fun registry => ∀ amount, amount.toNat ≤ 100 → depositRollbacks registry amount) :=
  LinkedArtifact.satisfies_of_registry [checkedVault, checkedToken] rfl boundedRollbacks

/-- A one-unit deposit into a full receipt traps after the authorized token transfer
    and preserves the full input ledger. -/
theorem receipt_overflow_rolls_back :
    LinkedArtifact.Satisfies [SdkTokenVault.Artifact.bytes, SdkTokenVault.Token.bytes] 30
      receiptOverflowRollback := by
  refine LinkedArtifact.satisfies_of_registry [checkedVault, checkedToken] rfl ?_
  change _ = _
  apply rollsBack
  decide +kernel

private instance (registry : LinkedLedger.Registry 30) (amount : BitVec 32) :
    Decidable (depositBalances registry amount) := by
  unfold depositBalances depositAccounting
  split <;> infer_instance

private theorem allDepositsChecked :
    (List.range 101).all
      (fun n => decide (depositBalances [checkedVault, checkedToken] (BitVec.ofNat 32 n))) = true := by
  decide +kernel

private theorem boundedDeposits (amount : BitVec 32) (withinBalance : amount.toNat ≤ 100) :
    depositBalances [checkedVault, checkedToken] amount :=
  checkedAmount _ allDepositsChecked amount withinBalance

/-- Every amount in the donor's initial balance succeeds with the specified accounting. -/
theorem deposit_amounts :
    LinkedArtifact.Satisfies [SdkTokenVault.Artifact.bytes, SdkTokenVault.Token.bytes] 30
      (fun registry => ∀ amount, amount.toNat ≤ 100 → depositBalances registry amount) :=
  LinkedArtifact.satisfies_of_registry [checkedVault, checkedToken] rfl boundedDeposits

end Replay

end SdkTokenVault
