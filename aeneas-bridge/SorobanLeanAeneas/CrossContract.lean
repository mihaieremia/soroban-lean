import SorobanLeanAeneas.HostBridge
import SorobanLeanAeneas.SacConservation
import SorobanLeanAeneas.ResultLemmas
import SorobanLeanAeneas.Audit
import SorobanLean.SDK.CrossContract

/-! # Protocol-Agnostic Cross-Contract Invocation & Multi-Contract Combinators

Provides reusable cross-contract execution, storage, event, and SAC-transfer
combinators over `SorobanLeanAeneas.HostBridge` and `SacConservation`:
1. Context switching (`withContractCtx`, `withContractEnv`), invoker grant
   installation (`addInvokerTransferGrant`), and single-contract wrappers
   (`sacTransferOn`, `storageSetOn`, `storageRemoveOn`, `emitEventOn`).
2. `requireCond` and `OkOrPanic` panic/success composition lemmas.
3. Nested `ExceptT HostError (StateM LedgerState.State)` primitives
   (`nestedSacTransfer`, `nestedStorageSet`, `nestedEmitEvent`, `nestedSacApprove`,
   `nestedSacAllowance`, `nestedSacTransferFrom`) and `exceptState_bind_ok`.
4. Composite cross-contract patterns (`invokeWriteEmit`, `invokeTransferWriteEmit`)
   with full conservation, slot-isolation, and event-emission specifications.
-/

namespace SorobanLeanAeneas.CrossContract

open Aeneas Aeneas.Std Result
open SorobanLean.Host
open SorobanLean.SDK
open SorobanLeanAeneas.HostBridge
open SorobanLeanAeneas.SacConservation
open SorobanLeanAeneas.ResultLemmas

/-! ## 1. Context Switching, Grants, & Contract-Scoped Operations -/

/-- Switch the active `currentContract` in a `LedgerState.Context`. -/
def withContractCtx (ctx : LedgerState.Context) (cid : Auth.ContractId) : LedgerState.Context :=
  { ctx with storage := { ctx.storage with currentContract := cid } }

/-- Switch the active `currentContract` in an `EnvState`. -/
def withContractEnv (env : EnvState) (cid : Auth.ContractId) : EnvState :=
  { env with ctx := withContractCtx env.ctx cid }

/-- Add a single-invocation contract auth grant (`authorize_transfer_as_current` in Rust). -/
def addInvokerTransferGrant (env : EnvState) (tokenId : Auth.ContractId)
    (sender dest : StellarAsset.Address) (amt : Int) : Result EnvState :=
  let tree : Auth.Tree RuntimeVal :=
    .node ⟨tokenId, "transfer", [sender.value, dest.value, StellarAsset.intValue amt]⟩ []
  match env.state.auth.addInvokerGrants [tree] with
  | .ok auth => ok { env with state := { env.state with auth } }
  | .error _ => fail .panic

/-- Cross-contract SAC transfer invoking `tokenId.transfer(sender, dest, amt)` through
`HostBridge.invokeContract` (`LedgerState.call .prohibited`) and `StellarAsset.transfer`. -/
def sacTransferOn (env : EnvState) (tokenId : Auth.ContractId)
    (sender dest : StellarAsset.Address) (amt : Int) : Result EnvState := do
  let tokenCtx := withContractCtx env.ctx tokenId
  let res ← HostBridge.invokeContract env tokenId "transfer"
    [sender.value, dest.value, StellarAsset.intValue amt]
    (LedgerState.liftExcept fun st =>
      (StellarAsset.transfer tokenCtx st sender dest none amt).map (.void, ·))
  ok res.2

/-- Run a typed persistent storage write on a specific contract ID, keeping `env.ctx`. -/
def storageSetOn {Key Value DecodeError : Type} (env : EnvState) (cid : Auth.ContractId)
    (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError)
    (key : Key) (value : Value) : Result EnvState := do
  let next ← HostBridge.storageSet (withContractEnv env cid) .persistent codec key value
  ok { env with state := next.state }

/-- Run a typed persistent storage removal on a specific contract ID, keeping `env.ctx`. -/
def storageRemoveOn {Key Value DecodeError : Type} (env : EnvState) (cid : Auth.ContractId)
    (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError)
    (key : Key) : Result EnvState := do
  let next ← HostBridge.storageRemove (withContractEnv env cid) .persistent codec key
  ok { env with state := next.state }

/-- Run a typed temporary storage write on a specific contract ID, keeping `env.ctx`. -/
def temporaryStorageSetOn {Key Value DecodeError : Type} (env : EnvState) (cid : Auth.ContractId)
    (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError)
    (key : Key) (value : Value) : Result EnvState := do
  let next ← HostBridge.storageSet (withContractEnv env cid) .temporary codec key value
  ok { env with state := next.state }

/-- Run a typed temporary storage removal on a specific contract ID, keeping `env.ctx`. -/
def temporaryStorageRemoveOn {Key Value DecodeError : Type} (env : EnvState)
    (cid : Auth.ContractId) (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError)
    (key : Key) : Result EnvState := do
  let next ← HostBridge.storageRemove (withContractEnv env cid) .temporary codec key
  ok { env with state := next.state }

/-- Emit a contract event attributed to `cid`, keeping `env.ctx`. -/
def emitEventOn (env : EnvState) (cid : Auth.ContractId)
    (topics : List RuntimeVal) (data : RuntimeVal) : Result EnvState := do
  let next ← HostBridge.emitEvent (withContractEnv env cid) topics data
  ok { env with state := next.state }

theorem addInvokerTransferGrant_ok {env next : EnvState} {tokenId : Auth.ContractId}
    {sender dest : StellarAsset.Address} {amt : Int}
    (h : addInvokerTransferGrant env tokenId sender dest amt = ok next) :
    next.ctx = env.ctx ∧ next.state.store = env.state.store ∧ next.state.events = env.state.events := by
  dsimp only [addInvokerTransferGrant] at h
  split at h
  · simp only [ok.injEq] at h; subst next; exact ⟨rfl, rfl, rfl⟩
  · simp [Result.fail_eq_vis] at h

theorem storageSetOn_preserves_ctx {Key Value DecodeError : Type} {env next : EnvState}
    {cid : Auth.ContractId} {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError}
    {k : Key} {v : Value} (h : storageSetOn env cid codec k v = ok next) :
    next.ctx = env.ctx := by
  unfold storageSetOn at h
  obtain ⟨_, _, hRet⟩ := result_bind_ok h
  simp only [ok.injEq] at hRet
  subst next; rfl

theorem storageSetOn_preserves_other_slots {Key Value DecodeError : Type} {env next : EnvState}
    {cid : Auth.ContractId} {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError}
    {k : Key} {v : Value} (h : storageSetOn env cid codec k v = ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (hNe : slot ≠ ⟨cid, .persistent, codec.encodeKey k⟩) :
    next.state.store slot = env.state.store slot := by
  unfold storageSetOn at h
  obtain ⟨_, hSet, hRet⟩ := result_bind_ok h
  simp only [ok.injEq] at hRet
  subst next
  exact HostBridge.storageSet_preserves_other_slots hSet slot
    (by simpa [withContractEnv, withContractCtx, Storage.Context.slot] using hNe)

theorem storageSetOn_preserves_sacBal {Key Value DecodeError : Type}
    {env next : EnvState} {cid tokenId : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError}
    {k : Key} {v : Value} (hNe : cid ≠ tokenId)
    (h : storageSetOn env cid codec k v = ok next) (owner : Auth.ContractId) :
    sacBalOf tokenId next.state.store owner = sacBalOf tokenId env.state.store owner := by
  apply sacBalOf_eq_of_slot_eq
  apply storageSetOn_preserves_other_slots h
  intro hEq
  exact hNe (congrArg Storage.Slot.contract hEq).symm

theorem storageRemoveOn_preserves_ctx {Key Value DecodeError : Type} {env next : EnvState}
    {cid : Auth.ContractId} {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError}
    {k : Key} (h : storageRemoveOn env cid codec k = ok next) :
    next.ctx = env.ctx := by
  unfold storageRemoveOn at h
  obtain ⟨_, _, hRet⟩ := result_bind_ok h
  simp only [ok.injEq] at hRet
  subst next; rfl

theorem storageRemoveOn_preserves_other_slots {Key Value DecodeError : Type} {env next : EnvState}
    {cid : Auth.ContractId} {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError}
    {k : Key} (h : storageRemoveOn env cid codec k = ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (hNe : slot ≠ ⟨cid, .persistent, codec.encodeKey k⟩) :
    next.state.store slot = env.state.store slot := by
  unfold storageRemoveOn at h
  obtain ⟨_, hRem, hRet⟩ := result_bind_ok h
  simp only [ok.injEq] at hRet
  subst next
  exact HostBridge.storageRemove_preserves_other_slots hRem slot
    (by simpa [withContractEnv, withContractCtx, Storage.Context.slot] using hNe)

theorem storageRemoveOn_clears_slot {Key Value DecodeError : Type} {env next : EnvState}
    {cid : Auth.ContractId} {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError}
    {k : Key} (h : storageRemoveOn env cid codec k = ok next) :
    next.state.store ⟨cid, .persistent, codec.encodeKey k⟩ = none := by
  unfold storageRemoveOn at h
  obtain ⟨_, hRem, hRet⟩ := result_bind_ok h
  simp only [ok.injEq] at hRet
  subst next
  exact HostBridge.storageRemove_clears_slot hRem

theorem storageRemoveOn_preserves_sacBal {Key Value DecodeError : Type}
    {env next : EnvState} {cid tokenId : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError}
    {k : Key} (hNe : cid ≠ tokenId)
    (h : storageRemoveOn env cid codec k = ok next) (owner : Auth.ContractId) :
    sacBalOf tokenId next.state.store owner = sacBalOf tokenId env.state.store owner := by
  apply sacBalOf_eq_of_slot_eq
  apply storageRemoveOn_preserves_other_slots h
  intro hEq
  exact hNe (congrArg Storage.Slot.contract hEq).symm

theorem temporaryStorageSetOn_preserves_ctx {Key Value DecodeError : Type}
    {env next : EnvState} {cid : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError} {key : Key} {value : Value}
    (h : temporaryStorageSetOn env cid codec key value = ok next) : next.ctx = env.ctx := by
  unfold temporaryStorageSetOn at h
  obtain ⟨mid, hSet, hRet⟩ := result_bind_ok h
  simp only [ok.injEq] at hRet
  subst next
  obtain ⟨_, _, rfl⟩ := HostBridge.liftStorageError_env_ok hSet
  rfl

theorem temporaryStorageSetOn_preserves_other_slots {Key Value DecodeError : Type}
    {env next : EnvState} {cid : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError} {key : Key} {value : Value}
    (h : temporaryStorageSetOn env cid codec key value = ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (hNe : slot ≠ ⟨cid, .temporary, codec.encodeKey key⟩) :
    next.state.store slot = env.state.store slot := by
  unfold temporaryStorageSetOn at h
  obtain ⟨_, hSet, hRet⟩ := result_bind_ok h
  simp only [ok.injEq] at hRet
  subst next
  exact HostBridge.storageSet_preserves_other_slots hSet slot
    (by simpa [withContractEnv, withContractCtx, Storage.Context.slot] using hNe)

theorem temporaryStorageSetOn_preserves_other_durabilities {Key Value DecodeError : Type}
    {env next : EnvState} {cid : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError} {key : Key} {value : Value}
    (h : temporaryStorageSetOn env cid codec key value = ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal) (hDurability : slot.durability ≠ .temporary) :
    next.state.store slot = env.state.store slot := by
  apply temporaryStorageSetOn_preserves_other_slots h
  intro hEq
  exact hDurability (congrArg Storage.Slot.durability hEq)

theorem temporaryStorageSetOn_preserves_other_contracts {Key Value DecodeError : Type}
    {env next : EnvState} {cid : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError} {key : Key} {value : Value}
    (h : temporaryStorageSetOn env cid codec key value = ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal) (hContract : slot.contract ≠ cid) :
    next.state.store slot = env.state.store slot := by
  apply temporaryStorageSetOn_preserves_other_slots h
  intro hEq
  exact hContract (congrArg Storage.Slot.contract hEq)

theorem temporaryStorageSetOn_preserves_other_durability {Key Value DecodeError : Type}
    {env next : EnvState} {cid : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError} {key : Key} {value : Value}
    (h : temporaryStorageSetOn env cid codec key value = ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal) (hDurability : slot.durability ≠ .temporary) :
    next.state.store slot = env.state.store slot :=
  temporaryStorageSetOn_preserves_other_durabilities h slot hDurability

theorem temporaryStorageSetOn_preserves_other_contract {Key Value DecodeError : Type}
    {env next : EnvState} {cid : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError} {key : Key} {value : Value}
    (h : temporaryStorageSetOn env cid codec key value = ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal) (hContract : slot.contract ≠ cid) :
    next.state.store slot = env.state.store slot :=
  temporaryStorageSetOn_preserves_other_contracts h slot hContract

theorem temporaryStorageSetOn_preserves_events {Key Value DecodeError : Type}
    {env next : EnvState} {cid : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError} {key : Key} {value : Value}
    (h : temporaryStorageSetOn env cid codec key value = ok next) :
    next.state.events = env.state.events := by
  unfold temporaryStorageSetOn at h
  obtain ⟨mid, hSet, hRet⟩ := result_bind_ok h
  simp only [ok.injEq] at hRet
  subst next
  obtain ⟨_, _, rfl⟩ := HostBridge.liftStorageError_env_ok hSet
  rfl

theorem temporaryStorageSetOn_preserves_auth {Key Value DecodeError : Type}
    {env next : EnvState} {cid : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError} {key : Key} {value : Value}
    (h : temporaryStorageSetOn env cid codec key value = ok next) :
    next.state.auth = env.state.auth ∧ next.state.delegatedAuth = env.state.delegatedAuth ∧
      next.state.signedAuthorization = env.state.signedAuthorization := by
  unfold temporaryStorageSetOn at h
  obtain ⟨mid, hSet, hRet⟩ := result_bind_ok h
  simp only [ok.injEq] at hRet
  subst next
  obtain ⟨_, _, rfl⟩ := HostBridge.liftStorageError_env_ok hSet
  exact ⟨rfl, rfl, rfl⟩

theorem temporaryStorageRemoveOn_preserves_ctx {Key Value DecodeError : Type}
    {env next : EnvState} {cid : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError} {key : Key}
    (h : temporaryStorageRemoveOn env cid codec key = ok next) : next.ctx = env.ctx := by
  unfold temporaryStorageRemoveOn at h
  obtain ⟨mid, hRemove, hRet⟩ := result_bind_ok h
  simp only [ok.injEq] at hRet
  subst next
  obtain ⟨_, _, rfl⟩ := HostBridge.liftStorageError_env_ok hRemove
  rfl

theorem temporaryStorageRemoveOn_preserves_other_slots {Key Value DecodeError : Type}
    {env next : EnvState} {cid : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError} {key : Key}
    (h : temporaryStorageRemoveOn env cid codec key = ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (hNe : slot ≠ ⟨cid, .temporary, codec.encodeKey key⟩) :
    next.state.store slot = env.state.store slot := by
  unfold temporaryStorageRemoveOn at h
  obtain ⟨_, hRemove, hRet⟩ := result_bind_ok h
  simp only [ok.injEq] at hRet
  subst next
  exact HostBridge.storageRemove_preserves_other_slots hRemove slot
    (by simpa [withContractEnv, withContractCtx, Storage.Context.slot] using hNe)

theorem temporaryStorageRemoveOn_preserves_other_durabilities {Key Value DecodeError : Type}
    {env next : EnvState} {cid : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError} {key : Key}
    (h : temporaryStorageRemoveOn env cid codec key = ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal) (hDurability : slot.durability ≠ .temporary) :
    next.state.store slot = env.state.store slot := by
  apply temporaryStorageRemoveOn_preserves_other_slots h
  intro hEq
  exact hDurability (congrArg Storage.Slot.durability hEq)

theorem temporaryStorageRemoveOn_preserves_other_contracts {Key Value DecodeError : Type}
    {env next : EnvState} {cid : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError} {key : Key}
    (h : temporaryStorageRemoveOn env cid codec key = ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal) (hContract : slot.contract ≠ cid) :
    next.state.store slot = env.state.store slot := by
  apply temporaryStorageRemoveOn_preserves_other_slots h
  intro hEq
  exact hContract (congrArg Storage.Slot.contract hEq)

theorem temporaryStorageRemoveOn_preserves_other_durability {Key Value DecodeError : Type}
    {env next : EnvState} {cid : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError} {key : Key}
    (h : temporaryStorageRemoveOn env cid codec key = ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal) (hDurability : slot.durability ≠ .temporary) :
    next.state.store slot = env.state.store slot :=
  temporaryStorageRemoveOn_preserves_other_durabilities h slot hDurability

theorem temporaryStorageRemoveOn_preserves_other_contract {Key Value DecodeError : Type}
    {env next : EnvState} {cid : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError} {key : Key}
    (h : temporaryStorageRemoveOn env cid codec key = ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal) (hContract : slot.contract ≠ cid) :
    next.state.store slot = env.state.store slot :=
  temporaryStorageRemoveOn_preserves_other_contracts h slot hContract

theorem temporaryStorageRemoveOn_clears_slot {Key Value DecodeError : Type}
    {env next : EnvState} {cid : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError} {key : Key}
    (h : temporaryStorageRemoveOn env cid codec key = ok next) :
    next.state.store ⟨cid, .temporary, codec.encodeKey key⟩ = none := by
  unfold temporaryStorageRemoveOn at h
  obtain ⟨_, hRemove, hRet⟩ := result_bind_ok h
  simp only [ok.injEq] at hRet
  subst next
  simpa [withContractEnv, withContractCtx, Storage.Context.slot] using
    HostBridge.storageRemove_clears_slot hRemove

theorem temporaryStorageRemoveOn_preserves_events {Key Value DecodeError : Type}
    {env next : EnvState} {cid : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError} {key : Key}
    (h : temporaryStorageRemoveOn env cid codec key = ok next) :
    next.state.events = env.state.events := by
  unfold temporaryStorageRemoveOn at h
  obtain ⟨mid, hRemove, hRet⟩ := result_bind_ok h
  simp only [ok.injEq] at hRet
  subst next
  obtain ⟨_, _, rfl⟩ := HostBridge.liftStorageError_env_ok hRemove
  rfl

theorem temporaryStorageRemoveOn_preserves_auth {Key Value DecodeError : Type}
    {env next : EnvState} {cid : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError} {key : Key}
    (h : temporaryStorageRemoveOn env cid codec key = ok next) :
    next.state.auth = env.state.auth ∧ next.state.delegatedAuth = env.state.delegatedAuth ∧
      next.state.signedAuthorization = env.state.signedAuthorization := by
  unfold temporaryStorageRemoveOn at h
  obtain ⟨mid, hRemove, hRet⟩ := result_bind_ok h
  simp only [ok.injEq] at hRet
  subst next
  obtain ⟨_, _, rfl⟩ := HostBridge.liftStorageError_env_ok hRemove
  exact ⟨rfl, rfl, rfl⟩

/-- Complete frame for an ordinary temporary data write, explicitly excluding auth nonce slots. -/
theorem temporaryStorageSetOn_non_nonce_frame {Key Value DecodeError : Type}
    {env next : EnvState} {cid : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError} {key : Key} {value : Value}
    (h : temporaryStorageSetOn env cid codec key value = ok next)
    (_hNonNonce : ∀ nonce, (⟨cid, .temporary, codec.encodeKey key⟩ :
      Storage.Slot Auth.ContractId RuntimeVal) ≠ LedgerState.nonceSlot nonce) :
    next.ctx = env.ctx ∧ next.state.events = env.state.events ∧
      next.state.auth = env.state.auth ∧ next.state.delegatedAuth = env.state.delegatedAuth ∧
      next.state.signedAuthorization = env.state.signedAuthorization ∧
      ∀ slot, slot ≠ ⟨cid, .temporary, codec.encodeKey key⟩ →
        next.state.store slot = env.state.store slot := by
  obtain ⟨hAuth, hDelegated, hSigned⟩ := temporaryStorageSetOn_preserves_auth h
  exact ⟨temporaryStorageSetOn_preserves_ctx h, temporaryStorageSetOn_preserves_events h,
    hAuth, hDelegated, hSigned, temporaryStorageSetOn_preserves_other_slots h⟩

/-- Complete frame for an ordinary temporary data removal, explicitly excluding auth nonce slots. -/
theorem temporaryStorageRemoveOn_non_nonce_frame {Key Value DecodeError : Type}
    {env next : EnvState} {cid : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError} {key : Key}
    (h : temporaryStorageRemoveOn env cid codec key = ok next)
    (_hNonNonce : ∀ nonce, (⟨cid, .temporary, codec.encodeKey key⟩ :
      Storage.Slot Auth.ContractId RuntimeVal) ≠ LedgerState.nonceSlot nonce) :
    next.ctx = env.ctx ∧ next.state.events = env.state.events ∧
      next.state.auth = env.state.auth ∧ next.state.delegatedAuth = env.state.delegatedAuth ∧
      next.state.signedAuthorization = env.state.signedAuthorization ∧
      ∀ slot, slot ≠ ⟨cid, .temporary, codec.encodeKey key⟩ →
        next.state.store slot = env.state.store slot := by
  obtain ⟨hAuth, hDelegated, hSigned⟩ := temporaryStorageRemoveOn_preserves_auth h
  exact ⟨temporaryStorageRemoveOn_preserves_ctx h, temporaryStorageRemoveOn_preserves_events h,
    hAuth, hDelegated, hSigned, temporaryStorageRemoveOn_preserves_other_slots h⟩

theorem emitEventOn_spec (env : EnvState) (cid : Auth.ContractId)
    (topics : List RuntimeVal) (data : RuntimeVal) :
    ∃ next, emitEventOn env cid topics data = ok next ∧
      next.ctx = env.ctx ∧
      next.state.store = env.state.store ∧
      next.state.events.toList = env.state.events.toList ++
        [⟨cid, topics, data, false, true⟩] := by
  refine ⟨{ env with state := { env.state with events := Events.publish env.state.events cid topics data } },
    ?_, rfl, rfl, Events.publish_spec _ _ _ _⟩
  simp [emitEventOn, HostBridge.emitEvent, withContractEnv, withContractCtx, LedgerState.Context.contractId]

/-! ## 2. `requireCond`, `OkOrPanic`, & `exceptState_bind_ok` -/

/-- Boolean guard returning `ok ()` when `c = true` and `fail .panic` when `c = false`. -/
def requireCond (c : Bool) : Result Unit :=
  if c then ok () else fail .panic

theorem requireCond_eq_ok {c : Bool} (h : requireCond c = ok ()) : c = true := by
  cases c <;> simp [requireCond, Result.fail_eq_vis] at h ⊢

@[simp] theorem requireCond_true : requireCond true = ok () := rfl
@[simp] theorem requireCond_false : requireCond false = fail .panic := rfl

/-- Predicate stating a `Result` computation either succeeds (`ok a`) or traps (`fail .panic`),
never diverging or failing with another error. -/
def OkOrPanic {α : Type} (m : Result α) : Prop :=
  (∃ a, m = ok a) ∨ m = fail .panic

theorem okOrPanic_bind_fail_panic {α β : Type} {m : Result α} {f : α → Result β}
    (hm : OkOrPanic m) (hf : ∀ a, f a = fail .panic) :
    (do let a ← m; f a) = fail .panic := by
  rcases hm with ⟨a, rfl⟩ | rfl
  · simpa using hf a
  · simp

theorem okOrPanic_bind {α β : Type} {m : Result α} {f : α → Result β}
    (hm : OkOrPanic m) (hf : ∀ a, OkOrPanic (f a)) :
    OkOrPanic (do let a ← m; f a) := by
  rcases hm with ⟨a, rfl⟩ | rfl
  · simpa using hf a
  · right; simp

theorem okOrPanic_requireCond (c : Bool) : OkOrPanic (requireCond c) := by
  cases c
  · right; rfl
  · left; exact ⟨(), rfl⟩

theorem okOrPanic_liftHost {α : Type} (res : Except HostError α) :
    OkOrPanic (HostBridge.liftHost res) := by
  cases res with
  | ok a => left; exact ⟨a, rfl⟩
  | error _ => right; rfl

theorem okOrPanic_requireAuth (env : EnvState) (who : StellarAsset.Address) :
    OkOrPanic (HostBridge.requireAuth env who) :=
  okOrPanic_liftHost _

theorem okOrPanic_invokeContract (env : EnvState) (calleeId : Auth.ContractId)
    (func : String) (args : List RuntimeVal)
    (body : ExceptT HostError (StateM LedgerState.State) RuntimeVal) :
    OkOrPanic (HostBridge.invokeContract env calleeId func args body) :=
  okOrPanic_liftHost _

theorem okOrPanic_sacTransferOn (env : EnvState) (tokenId : Auth.ContractId)
    (sender dest : StellarAsset.Address) (amt : Int) :
    OkOrPanic (sacTransferOn env tokenId sender dest amt) :=
  okOrPanic_bind (okOrPanic_invokeContract _ _ _ _ _) (fun _ => Or.inl ⟨_, rfl⟩)

theorem okOrPanic_addInvokerTransferGrant (env : EnvState) (tokenId : Auth.ContractId)
    (sender dest : StellarAsset.Address) (amt : Int) :
    OkOrPanic (addInvokerTransferGrant env tokenId sender dest amt) := by
  dsimp only [addInvokerTransferGrant]
  split
  · left; exact ⟨_, rfl⟩
  · right; rfl

theorem okOrPanic_storageSet {Key Value DecodeError : Type} (env : EnvState)
    (d : Storage.Durability)
    (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError)
    (k : Key) (v : Value) : OkOrPanic (HostBridge.storageSet env d codec k v) := by
  unfold HostBridge.storageSet HostBridge.liftStorageError
  exact okOrPanic_liftHost _

theorem okOrPanic_storageSetOn {Key Value DecodeError : Type} (env : EnvState)
    (cid : Auth.ContractId) (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError)
    (k : Key) (v : Value) : OkOrPanic (storageSetOn env cid codec k v) :=
  okOrPanic_bind (okOrPanic_storageSet _ _ _ _ _) (fun _ => Or.inl ⟨_, rfl⟩)

theorem okOrPanic_temporaryStorageSetOn {Key Value DecodeError : Type} (env : EnvState)
    (cid : Auth.ContractId) (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError)
    (key : Key) (value : Value) : OkOrPanic (temporaryStorageSetOn env cid codec key value) :=
  okOrPanic_bind (okOrPanic_storageSet _ _ _ _ _) (fun _ => Or.inl ⟨_, rfl⟩)

theorem okOrPanic_storageRemove {Key Value DecodeError : Type} (env : EnvState)
    (d : Storage.Durability)
    (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError)
    (k : Key) : OkOrPanic (HostBridge.storageRemove env d codec k) := by
  unfold HostBridge.storageRemove HostBridge.liftStorageError
  exact okOrPanic_liftHost _

theorem okOrPanic_storageRemoveOn {Key Value DecodeError : Type} (env : EnvState)
    (cid : Auth.ContractId) (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError)
    (k : Key) : OkOrPanic (storageRemoveOn env cid codec k) :=
  okOrPanic_bind (okOrPanic_storageRemove _ _ _ _) (fun _ => Or.inl ⟨_, rfl⟩)

theorem okOrPanic_temporaryStorageRemoveOn {Key Value DecodeError : Type} (env : EnvState)
    (cid : Auth.ContractId) (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError)
    (key : Key) : OkOrPanic (temporaryStorageRemoveOn env cid codec key) :=
  okOrPanic_bind (okOrPanic_storageRemove _ _ _ _) (fun _ => Or.inl ⟨_, rfl⟩)

theorem okOrPanic_emitEventOn (env : EnvState) (cid : Auth.ContractId)
    (topics : List RuntimeVal) (data : RuntimeVal) :
    OkOrPanic (emitEventOn env cid topics data) :=
  let ⟨next, hEq, _, _, _⟩ := emitEventOn_spec env cid topics data
  Or.inl ⟨next, hEq⟩

/-- Unpack a sequential bind inside `ExceptT HostError (StateM LedgerState.State)`. -/
theorem exceptState_bind_ok {α β : Type}
    {m : ExceptT HostError (StateM LedgerState.State) α}
    {k : α → ExceptT HostError (StateM LedgerState.State) β}
    {st finalSt : LedgerState.State} {res : β}
    (h : (do let a ← m; k a).run st = (.ok res, finalSt)) :
    ∃ a midSt, m.run st = (.ok a, midSt) ∧ (k a).run midSt = (.ok res, finalSt) := by
  dsimp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, StateT.bind] at h
  cases hm : m st with
  | mk r midSt =>
    rw [hm] at h
    cases r with
    | error e => cases (Prod.mk.inj h).1
    | ok a => exact ⟨a, midSt, hm, h⟩

/-! ## 3. `sacTransferOn` Elimination, Balance Effects & Conservation -/

private theorem ledgerCall_liftExcept_ok {calleeId : Auth.ContractId}
    {func : String} {args : List RuntimeVal}
    {fn : LedgerState.State → Except HostError (RuntimeVal × LedgerState.State)}
    {st nextSt : LedgerState.State} {ret : RuntimeVal}
    (h : LedgerState.call .prohibited calleeId func args (LedgerState.liftExcept fn) st =
      (.ok ret, nextSt)) :
    ∃ childSt,
      LedgerState.checkReentry .prohibited st.activeFrames calleeId = .ok () ∧
      fn (LedgerState.pushAuthFrame ⟨calleeId, func, args⟩ st) = .ok (ret, childSt) ∧
      nextSt = LedgerState.popAuthFrame childSt := by
  unfold LedgerState.call at h
  cases hRe : LedgerState.checkReentry .prohibited st.activeFrames calleeId with
  | error => simp only [hRe] at h; cases (Prod.mk.inj h).1
  | ok u =>
    cases u
    simp only [hRe] at h
    dsimp only [ExceptT.run, LedgerState.liftExcept] at h
    cases hFn : fn (LedgerState.pushAuthFrame ⟨calleeId, func, args⟩ st) with
    | error => rw [hFn] at h; cases (Prod.mk.inj h).1
    | ok pair =>
      rcases pair with ⟨v, childSt⟩
      rw [hFn] at h
      obtain ⟨hV, rfl⟩ := Prod.mk.inj h
      cases hV
      exact ⟨childSt, rfl, rfl, rfl⟩

theorem sacTransferOn_elim {env next : EnvState} {tokenId : Auth.ContractId}
    {sender dest : StellarAsset.Address} {amt : Int}
    (h : sacTransferOn env tokenId sender dest amt = ok next) :
    next.ctx = env.ctx ∧
    ∃ childSt,
      StellarAsset.transfer (withContractCtx env.ctx tokenId)
        (LedgerState.pushAuthFrame ⟨tokenId, "transfer", [sender.value, dest.value, StellarAsset.intValue amt]⟩ env.state)
        sender dest none amt = .ok childSt ∧
      next.state = LedgerState.popAuthFrame childSt ∧
      next.state.store = childSt.store ∧
      next.state.events = childSt.events := by
  unfold sacTransferOn at h
  obtain ⟨⟨_, mid⟩, hInv, hRet⟩ := result_bind_ok h
  simp only [ok.injEq] at hRet
  subst next
  obtain ⟨childSt, _, hRun, rfl⟩ := HostBridge.invokeContract_elim hInv
  dsimp only [ExceptT.run, LedgerState.liftExcept] at hRun
  cases hT : StellarAsset.transfer (withContractCtx env.ctx tokenId)
      (LedgerState.pushAuthFrame ⟨tokenId, "transfer", [sender.value, dest.value, StellarAsset.intValue amt]⟩ env.state)
      sender dest none amt with
  | error => simp only [hT, Except.map] at hRun; cases (Prod.mk.inj hRun).1
  | ok st =>
    simp only [hT, Except.map] at hRun
    have hCh : st = childSt := (Prod.mk.inj hRun).2
    subst hCh
    exact ⟨rfl, st, rfl, rfl, rfl, rfl⟩

theorem sacTransferOn_balance_effect {env next : EnvState} {tokenId src dst : Auth.ContractId}
    {amt : Int} (h : sacTransferOn env tokenId (.contract src) (.contract dst) amt = ok next) :
    0 ≤ amt ∧
    (src = dst → ∀ p, sacBalOf tokenId next.state.store p = sacBalOf tokenId env.state.store p) ∧
    (src ≠ dst →
      sacBalOf tokenId next.state.store src = sacBalOf tokenId env.state.store src - amt ∧
      sacBalOf tokenId next.state.store dst = sacBalOf tokenId env.state.store dst + amt ∧
      ∀ p, p ≠ src → p ≠ dst →
        sacBalOf tokenId next.state.store p = sacBalOf tokenId env.state.store p) := by
  obtain ⟨_, childSt, hT, _, hSt, _⟩ := sacTransferOn_elim h
  have hEff := stellarTransfer_contract_balance_effect hT
  simpa [withContractCtx, LedgerState.Context.contractId, LedgerState.pushAuthFrame, hSt] using hEff

theorem sacTransferOn_conserves_sum {env next : EnvState} {tokenId src dst : Auth.ContractId}
    {amt : Int} {parties : List Auth.ContractId}
    (hNodup : parties.Nodup) (hSrc : src ∈ parties) (hDst : dst ∈ parties)
    (h : sacTransferOn env tokenId (.contract src) (.contract dst) amt = ok next) :
    sumBalances tokenId next.state.store parties = sumBalances tokenId env.state.store parties := by
  obtain ⟨_, childSt, hT, _, hSt, _⟩ := sacTransferOn_elim h
  have hSum := stellarTransfer_conserves_sum hNodup hSrc hDst hT
  simpa [withContractCtx, LedgerState.Context.contractId, LedgerState.pushAuthFrame, hSt] using hSum

theorem sacTransferOn_preserves_non_sac_slots {env next : EnvState} {tokenId : Auth.ContractId}
    {sender dest : StellarAsset.Address} {amt : Int}
    (h : sacTransferOn env tokenId sender dest amt = ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (hNonTemp : slot.durability ≠ .temporary)
    (hOutside : ∀ owner, slot ≠ ⟨tokenId, .persistent, SacContractBalance.key owner⟩) :
    next.state.store slot = env.state.store slot := by
  obtain ⟨_, childSt, hT, _, hSt, _⟩ := sacTransferOn_elim h
  rw [hSt]
  exact StellarAsset.transfer_preserves_persistent_other_slots hT slot hNonTemp
    (fun owner => by simpa [withContractCtx, Storage.Context.slot] using hOutside owner)

theorem sacTransferOn_preserves_other_token {env next : EnvState}
    {tokenId otherToken : Auth.ContractId} {sender dest : StellarAsset.Address} {amt : Int}
    (hNe : otherToken ≠ tokenId)
    (h : sacTransferOn env tokenId sender dest amt = ok next) :
    ∀ owner, sacBalOf otherToken next.state.store owner = sacBalOf otherToken env.state.store owner := by
  intro owner
  apply sacBalOf_eq_of_slot_eq
  apply sacTransferOn_preserves_non_sac_slots h _ (by simp)
  intro o hEq
  exact hNe (congrArg Storage.Slot.contract hEq)

theorem sacTransferOn_preserves_other_token_sum {env next : EnvState}
    {tokenId otherToken : Auth.ContractId} {sender dest : StellarAsset.Address} {amt : Int}
    {parties : List Auth.ContractId}
    (hNe : otherToken ≠ tokenId)
    (h : sacTransferOn env tokenId sender dest amt = ok next) :
    sumBalances otherToken next.state.store parties = sumBalances otherToken env.state.store parties :=
  sumBalances_congr fun p _ => sacTransferOn_preserves_other_token hNe h p

/-! ## 4. Nested `ExceptT HostError (StateM LedgerState.State)` Operations -/

/-- Execute a nested `StellarAsset.transfer` inside a `LedgerState.State` monad (within an active
callee contract frame so the callee directly authorizes its own outgoing transfers). -/
def nestedSacTransfer (baseCtx : LedgerState.Context) (tokenId : Auth.ContractId)
    (sender dest : StellarAsset.Address) (amt : Int) :
    ExceptT HostError (StateM LedgerState.State) Unit := fun st =>
  let tokenCtx := withContractCtx baseCtx tokenId
  let args := [sender.value, dest.value, StellarAsset.intValue amt]
  let (res, nextSt) := LedgerState.call .prohibited tokenId "transfer" args
    (LedgerState.liftExcept fun s => (StellarAsset.transfer tokenCtx s sender dest none amt).map (.void, ·)) st
  match res with
  | .ok _ => (.ok (), nextSt)
  | .error e => (.error e, nextSt)

/-- Execute a persistent storage write inside a `LedgerState.State` monad under `calleeId`. -/
def nestedStorageSet {Key Value DecodeError : Type} (baseCtx : LedgerState.Context)
    (calleeId : Auth.ContractId)
    (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError)
    (key : Key) (value : Value) : ExceptT HostError (StateM LedgerState.State) Unit := fun st =>
  let calleeCtx := withContractCtx baseCtx calleeId
  match Storage.set calleeCtx.storage st.store .persistent codec key value with
  | .ok store => (.ok (), { st with store })
  | .error err => (.error (HostError.ofStorageError err), st)

/-- Emit an event inside a `LedgerState.State` monad attributed to `calleeId`. -/
def nestedEmitEvent (calleeId : Auth.ContractId) (topics : List RuntimeVal) (data : RuntimeVal) :
    ExceptT HostError (StateM LedgerState.State) Unit := fun st =>
  (.ok (), { st with events := Events.publish st.events calleeId topics data })

/-- Execute a nested `StellarAsset.approve` inside a `LedgerState.State` monad. -/
def nestedSacApprove (baseCtx : LedgerState.Context) (tokenId : Auth.ContractId)
    (owner spender : StellarAsset.Address) (amt : Int) (liveUntil : UInt32) :
    ExceptT HostError (StateM LedgerState.State) Unit := fun st =>
  let tokenCtx := withContractCtx baseCtx tokenId
  let args := [owner.value, spender.value, StellarAsset.intValue amt, .u32 liveUntil.toBitVec]
  let (res, nextSt) := LedgerState.call .prohibited tokenId "approve" args
    (LedgerState.liftExcept fun s =>
      (StellarAsset.approve tokenCtx s owner spender amt liveUntil).map (.void, ·)) st
  match res with
  | .ok _ => (.ok (), nextSt)
  | .error e => (.error e, nextSt)

/-- Execute a nested `StellarAsset.allowance` query inside a `LedgerState.State` monad. -/
def nestedSacAllowance (baseCtx : LedgerState.Context) (tokenId : Auth.ContractId)
    (owner spender : StellarAsset.Address) :
    ExceptT HostError (StateM LedgerState.State) Int := fun st =>
  let tokenCtx := withContractCtx baseCtx tokenId
  let args := [owner.value, spender.value]
  let (res, nextSt) := LedgerState.call .prohibited tokenId "allowance" args
    (LedgerState.liftExcept fun s =>
      (StellarAsset.allowance tokenCtx s owner spender).map fun (q, s') =>
        (StellarAsset.intValue q, s')) st
  match res with
  | .ok val =>
    match StellarAsset.amount val with
    | .ok q => (.ok q, nextSt)
    | .error e => (.error e, nextSt)
  | .error e => (.error e, nextSt)

/-- Execute a nested `StellarAsset.transferFrom` inside a `LedgerState.State` monad. -/
def nestedSacTransferFrom (baseCtx : LedgerState.Context) (tokenId : Auth.ContractId)
    (spender owner dest : StellarAsset.Address) (amt : Int) :
    ExceptT HostError (StateM LedgerState.State) Unit := fun st =>
  let tokenCtx := withContractCtx baseCtx tokenId
  let args := [spender.value, owner.value, dest.value, StellarAsset.intValue amt]
  let (res, nextSt) := LedgerState.call .prohibited tokenId "transfer_from" args
    (LedgerState.liftExcept fun s =>
      (StellarAsset.transferFrom tokenCtx s spender owner dest amt).map (.void, ·)) st
  match res with
  | .ok _ => (.ok (), nextSt)
  | .error e => (.error e, nextSt)

theorem nestedSacTransfer_elim {baseCtx : LedgerState.Context} {tokenId : Auth.ContractId}
    {sender dest : StellarAsset.Address} {amt : Int} {st nextSt : LedgerState.State}
    (h : (nestedSacTransfer baseCtx tokenId sender dest amt).run st = (.ok (), nextSt)) :
    ∃ childSt,
      StellarAsset.transfer (withContractCtx baseCtx tokenId)
        (LedgerState.pushAuthFrame ⟨tokenId, "transfer", [sender.value, dest.value, StellarAsset.intValue amt]⟩ st)
        sender dest none amt = .ok childSt ∧
      nextSt = LedgerState.popAuthFrame childSt ∧
      nextSt.store = childSt.store ∧
      nextSt.events = childSt.events := by
  dsimp only [ExceptT.run, nestedSacTransfer] at h
  cases hC : LedgerState.call .prohibited tokenId "transfer"
      [sender.value, dest.value, StellarAsset.intValue amt]
      (LedgerState.liftExcept fun s =>
        (StellarAsset.transfer (withContractCtx baseCtx tokenId) s sender dest none amt).map (.void, ·)) st with
  | mk res st' =>
    rw [hC] at h
    cases res with
    | error => cases (Prod.mk.inj h).1
    | ok v =>
      have hSt' : st' = nextSt := (Prod.mk.inj h).2
      subst hSt'
      obtain ⟨childSt, _, hFn, rfl⟩ := ledgerCall_liftExcept_ok hC
      obtain ⟨s, hT, hEq⟩ := SacContractBalance.map_eq_ok hFn
      cases hEq
      exact ⟨childSt, hT, rfl, rfl, rfl⟩

theorem nestedSacTransfer_balance_effect {baseCtx : LedgerState.Context}
    {tokenId src dst : Auth.ContractId} {amt : Int} {st nextSt : LedgerState.State}
    (h : (nestedSacTransfer baseCtx tokenId (.contract src) (.contract dst) amt).run st = (.ok (), nextSt)) :
    0 ≤ amt ∧
    (src = dst → ∀ p, sacBalOf tokenId nextSt.store p = sacBalOf tokenId st.store p) ∧
    (src ≠ dst →
      sacBalOf tokenId nextSt.store src = sacBalOf tokenId st.store src - amt ∧
      sacBalOf tokenId nextSt.store dst = sacBalOf tokenId st.store dst + amt ∧
      ∀ p, p ≠ src → p ≠ dst →
        sacBalOf tokenId nextSt.store p = sacBalOf tokenId st.store p) := by
  obtain ⟨childSt, hT, _, hSt, _⟩ := nestedSacTransfer_elim h
  have hEff := stellarTransfer_contract_balance_effect hT
  simpa [withContractCtx, LedgerState.Context.contractId, LedgerState.pushAuthFrame, hSt] using hEff

theorem nestedSacTransfer_conserves_sum {baseCtx : LedgerState.Context}
    {tokenId src dst : Auth.ContractId} {amt : Int} {st nextSt : LedgerState.State}
    {parties : List Auth.ContractId}
    (hNodup : parties.Nodup) (hSrc : src ∈ parties) (hDst : dst ∈ parties)
    (h : (nestedSacTransfer baseCtx tokenId (.contract src) (.contract dst) amt).run st = (.ok (), nextSt)) :
    sumBalances tokenId nextSt.store parties = sumBalances tokenId st.store parties := by
  obtain ⟨childSt, hT, _, hSt, _⟩ := nestedSacTransfer_elim h
  have hSum := stellarTransfer_conserves_sum hNodup hSrc hDst hT
  simpa [withContractCtx, LedgerState.Context.contractId, LedgerState.pushAuthFrame, hSt] using hSum

theorem nestedSacTransfer_preserves_non_sac_slots {baseCtx : LedgerState.Context}
    {tokenId : Auth.ContractId} {sender dest : StellarAsset.Address} {amt : Int}
    {st nextSt : LedgerState.State}
    (h : (nestedSacTransfer baseCtx tokenId sender dest amt).run st = (.ok (), nextSt))
    (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (hNonTemp : slot.durability ≠ .temporary)
    (hOutside : ∀ owner, slot ≠ ⟨tokenId, .persistent, SacContractBalance.key owner⟩) :
    nextSt.store slot = st.store slot := by
  obtain ⟨childSt, hT, _, hSt, _⟩ := nestedSacTransfer_elim h
  rw [hSt]
  exact StellarAsset.transfer_preserves_persistent_other_slots hT slot hNonTemp
    (fun owner => by simpa [withContractCtx, Storage.Context.slot] using hOutside owner)

theorem nestedSacTransfer_preserves_other_token {baseCtx : LedgerState.Context}
    {tokenId otherToken : Auth.ContractId} {sender dest : StellarAsset.Address} {amt : Int}
    {st nextSt : LedgerState.State} (hNe : otherToken ≠ tokenId)
    (h : (nestedSacTransfer baseCtx tokenId sender dest amt).run st = (.ok (), nextSt)) :
    ∀ owner, sacBalOf otherToken nextSt.store owner = sacBalOf otherToken st.store owner := by
  intro owner
  apply sacBalOf_eq_of_slot_eq
  apply nestedSacTransfer_preserves_non_sac_slots h _ (by simp)
  intro o hEq
  exact hNe (congrArg Storage.Slot.contract hEq)

theorem nestedSacApprove_elim {baseCtx : LedgerState.Context} {tokenId : Auth.ContractId}
    {owner spender : StellarAsset.Address} {amt : Int} {liveUntil : UInt32}
    {st nextSt : LedgerState.State}
    (h : (nestedSacApprove baseCtx tokenId owner spender amt liveUntil).run st = (.ok (), nextSt)) :
    0 ≤ amt ∧
    (∃ store0, SacAllowance.write (withContractCtx baseCtx tokenId).storage
      (withContractCtx baseCtx tokenId).time store0 owner.value spender.value amt liveUntil =
        .ok nextSt.store) ∧
    ∀ slot, slot.durability ≠ .temporary → nextSt.store slot = st.store slot := by
  dsimp only [ExceptT.run, nestedSacApprove] at h
  cases hC : LedgerState.call .prohibited tokenId "approve"
      [owner.value, spender.value, StellarAsset.intValue amt, .u32 liveUntil.toBitVec]
      (LedgerState.liftExcept fun s =>
        (StellarAsset.approve (withContractCtx baseCtx tokenId) s owner spender amt liveUntil).map (.void, ·)) st with
  | mk res st' =>
    rw [hC] at h
    cases res with
    | error => cases (Prod.mk.inj h).1
    | ok v =>
      have hSt' : st' = nextSt := (Prod.mk.inj h).2
      subst hSt'
      obtain ⟨childSt, _, hFn, rfl⟩ := ledgerCall_liftExcept_ok hC
      obtain ⟨s, hApp, hEq⟩ := SacContractBalance.map_eq_ok hFn
      cases hEq
      unfold StellarAsset.approve at hApp
      by_cases hNeg : amt < 0
      · simp [hNeg, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hApp
      · simp only [hNeg, ↓reduceIte, Bind.bind, Except.bind] at hApp
        obtain ⟨checked, hAuth, hApp⟩ := SacContractBalance.successfulBind hApp
        obtain ⟨live, hExt, hApp⟩ := SacContractBalance.successfulBind hApp
        obtain ⟨store, hW, hEmit⟩ := SacContractBalance.successfulBind hApp
        have hChildStore : childSt.store = store := by
          obtain ⟨_, _, hPure⟩ := SacContractBalance.successfulBind hEmit
          cases hPure; rfl
        have hPopStore : (LedgerState.popAuthFrame childSt).store = store := hChildStore
        have hExtStore : live.store = checked.store := (StellarAsset.extend_preserves_fields hExt).1
        refine ⟨Int.not_lt.mp hNeg, ⟨live.store, hPopStore ▸ hW⟩, fun slot hNT => ?_⟩
        rw [hPopStore, SacAllowance.write_preserves_non_temp hW slot hNT, hExtStore]
        exact StellarAsset.authorize_preserves_non_nonce_slots hAuth slot fun key hK =>
          hNT (hK ▸ LedgerState.nonceSlot_durability key)

theorem nestedSacAllowance_elim {baseCtx : LedgerState.Context} {tokenId : Auth.ContractId}
    {owner spender : StellarAsset.Address} {q : Int} {st nextSt : LedgerState.State}
    (h : (nestedSacAllowance baseCtx tokenId owner spender).run st = (.ok q, nextSt)) :
    (∃ rawQ,
      SacAllowance.read (withContractCtx baseCtx tokenId).storage
        (withContractCtx baseCtx tokenId).time st.store owner.value spender.value = .ok rawQ ∧
      StellarAsset.amount (StellarAsset.intValue rawQ) = .ok q) ∧
    nextSt.store = st.store := by
  dsimp only [ExceptT.run, nestedSacAllowance] at h
  cases hC : LedgerState.call .prohibited tokenId "allowance" [owner.value, spender.value]
      (LedgerState.liftExcept fun s =>
        (StellarAsset.allowance (withContractCtx baseCtx tokenId) s owner spender).map fun (q, s') =>
          (StellarAsset.intValue q, s')) st with
  | mk res st' =>
    rw [hC] at h
    cases res with
    | error => cases (Prod.mk.inj h).1
    | ok val =>
      simp only at h
      cases hAmt : StellarAsset.amount val with
      | error => rw [hAmt] at h; cases (Prod.mk.inj h).1
      | ok q' =>
        rw [hAmt] at h
        obtain ⟨hQ, rfl⟩ := Prod.mk.inj h
        cases hQ
        obtain ⟨childSt, _, hFn, rfl⟩ := ledgerCall_liftExcept_ok hC
        obtain ⟨⟨rawQ, s⟩, hAll, hEq⟩ := SacContractBalance.map_eq_ok hFn
        obtain ⟨hValEq, hSEq⟩ := Prod.mk.inj hEq
        subst hValEq
        have hChildEq : childSt = s := hSEq.symm
        subst hChildEq
        unfold StellarAsset.allowance at hAll
        obtain ⟨live, hExt, hAll⟩ := SacContractBalance.successfulBind hAll
        obtain ⟨rawQ', hRead, hPure⟩ := SacContractBalance.successfulBind hAll
        simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
        obtain ⟨rfl, rfl⟩ := hPure
        have hExtStore : live.store = st.store := (StellarAsset.extend_preserves_fields hExt).1
        rw [hExtStore] at hRead
        exact ⟨⟨rawQ', hRead, hAmt⟩, hExtStore⟩

theorem nestedSacTransferFrom_elim {baseCtx : LedgerState.Context} {tokenId : Auth.ContractId}
    {spender owner dest : StellarAsset.Address} {amt : Int} {st nextSt : LedgerState.State}
    (h : (nestedSacTransferFrom baseCtx tokenId spender owner dest amt).run st = (.ok (), nextSt)) :
    ∃ childSt,
      StellarAsset.transferFrom (withContractCtx baseCtx tokenId)
        (LedgerState.pushAuthFrame ⟨tokenId, "transfer_from",
          [spender.value, owner.value, dest.value, StellarAsset.intValue amt]⟩ st)
        spender owner dest amt = .ok childSt ∧
      nextSt = LedgerState.popAuthFrame childSt ∧
      nextSt.store = childSt.store ∧
      nextSt.events = childSt.events := by
  dsimp only [ExceptT.run, nestedSacTransferFrom] at h
  cases hC : LedgerState.call .prohibited tokenId "transfer_from"
      [spender.value, owner.value, dest.value, StellarAsset.intValue amt]
      (LedgerState.liftExcept fun s =>
        (StellarAsset.transferFrom (withContractCtx baseCtx tokenId) s spender owner dest amt).map (.void, ·)) st with
  | mk res st' =>
    rw [hC] at h
    cases res with
    | error => cases (Prod.mk.inj h).1
    | ok v =>
      have hSt' : st' = nextSt := (Prod.mk.inj h).2
      subst hSt'
      obtain ⟨childSt, _, hFn, rfl⟩ := ledgerCall_liftExcept_ok hC
      obtain ⟨s, hT, hEq⟩ := SacContractBalance.map_eq_ok hFn
      cases hEq
      exact ⟨childSt, hT, rfl, rfl, rfl⟩

theorem nestedSacTransferFrom_balance_effect {baseCtx : LedgerState.Context}
    {tokenId : Auth.ContractId} {spender : StellarAsset.Address} {owner dst : Auth.ContractId}
    {amt : Int} {st nextSt : LedgerState.State}
    (h : (nestedSacTransferFrom baseCtx tokenId spender (.contract owner) (.contract dst) amt).run st =
      (.ok (), nextSt)) :
    0 ≤ amt ∧
    (owner = dst → ∀ p, sacBalOf tokenId nextSt.store p = sacBalOf tokenId st.store p) ∧
    (owner ≠ dst →
      sacBalOf tokenId nextSt.store owner = sacBalOf tokenId st.store owner - amt ∧
      sacBalOf tokenId nextSt.store dst = sacBalOf tokenId st.store dst + amt ∧
      ∀ p, p ≠ owner → p ≠ dst →
        sacBalOf tokenId nextSt.store p = sacBalOf tokenId st.store p) := by
  obtain ⟨childSt, hT, _, hSt, _⟩ := nestedSacTransferFrom_elim h
  have hEff := stellarTransferFrom_contract_balance_effect hT
  simpa [withContractCtx, LedgerState.Context.contractId, LedgerState.pushAuthFrame, hSt] using hEff

theorem nestedSacTransferFrom_conserves_sum {baseCtx : LedgerState.Context}
    {tokenId : Auth.ContractId} {spender : StellarAsset.Address} {owner dst : Auth.ContractId}
    {amt : Int} {st nextSt : LedgerState.State} {parties : List Auth.ContractId}
    (hNodup : parties.Nodup) (hOwner : owner ∈ parties) (hDst : dst ∈ parties)
    (h : (nestedSacTransferFrom baseCtx tokenId spender (.contract owner) (.contract dst) amt).run st =
      (.ok (), nextSt)) :
    sumBalances tokenId nextSt.store parties = sumBalances tokenId st.store parties := by
  obtain ⟨childSt, hT, _, hSt, _⟩ := nestedSacTransferFrom_elim h
  have hSum := stellarTransferFrom_conserves_sum hNodup hOwner hDst hT
  simpa [withContractCtx, LedgerState.Context.contractId, LedgerState.pushAuthFrame, hSt] using hSum

theorem nestedSacTransferFrom_preserves_non_sac_slots {baseCtx : LedgerState.Context}
    {tokenId : Auth.ContractId} {spender : StellarAsset.Address} {owner dest : Auth.ContractId}
    {amt : Int} {st nextSt : LedgerState.State}
    (h : (nestedSacTransferFrom baseCtx tokenId spender (.contract owner) (.contract dest) amt).run st =
      (.ok (), nextSt))
    (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (hNonTemp : slot.durability ≠ .temporary)
    (hOutside : ∀ o, slot ≠ ⟨tokenId, .persistent, SacContractBalance.key o⟩) :
    nextSt.store slot = st.store slot := by
  obtain ⟨childSt, hT, _, hSt, _⟩ := nestedSacTransferFrom_elim h
  rw [hSt]
  exact stellarTransferFrom_preserves_persistent_other_slots hT slot hNonTemp
    (fun o => by simpa [withContractCtx, Storage.Context.slot] using hOutside o)

theorem nestedSacTransferFrom_preserves_other_token {baseCtx : LedgerState.Context}
    {tokenId otherToken : Auth.ContractId} {spender : StellarAsset.Address}
    {owner dest : Auth.ContractId} {amt : Int} {st nextSt : LedgerState.State}
    (hNe : otherToken ≠ tokenId)
    (h : (nestedSacTransferFrom baseCtx tokenId spender (.contract owner) (.contract dest) amt).run st =
      (.ok (), nextSt)) :
    ∀ p, sacBalOf otherToken nextSt.store p = sacBalOf otherToken st.store p := by
  intro p
  apply sacBalOf_eq_of_slot_eq
  apply nestedSacTransferFrom_preserves_non_sac_slots h _ (by simp)
  intro o hEq
  exact hNe (congrArg Storage.Slot.contract hEq)

theorem nestedStorageSet_elim {Key Value DecodeError : Type} {baseCtx : LedgerState.Context}
    {calleeId : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError}
    {key : Key} {value : Value} {st nextSt : LedgerState.State}
    (h : (nestedStorageSet baseCtx calleeId codec key value).run st = (.ok (), nextSt)) :
    nextSt.events = st.events ∧
    ∀ slot, slot ≠ ⟨calleeId, .persistent, codec.encodeKey key⟩ →
      nextSt.store slot = st.store slot := by
  dsimp only [ExceptT.run, nestedStorageSet] at h
  cases hs : Storage.set (withContractCtx baseCtx calleeId).storage st.store .persistent codec key value with
  | error err =>
    rw [hs] at h
    cases (Prod.mk.inj h).1
  | ok store =>
    rw [hs] at h
    have hEq : { st with store := store } = nextSt := (Prod.mk.inj h).2
    subst hEq
    refine ⟨rfl, fun slot hNe => ?_⟩
    exact (Storage.put_contract_data_effect _ _ _ _ _ _ hs).2.2 slot
      (by simpa [withContractCtx, Storage.Context.slot] using hNe)

theorem nestedStorageSet_writes_value {Key Value DecodeError : Type} {baseCtx : LedgerState.Context}
    {calleeId : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError}
    {key : Key} {value : Value} {st nextSt : LedgerState.State}
    (h : (nestedStorageSet baseCtx calleeId codec key value).run st = (.ok (), nextSt)) :
    Storage.valueAt nextSt.store ⟨calleeId, .persistent, codec.encodeKey key⟩ =
      some (codec.encodeValue value) := by
  dsimp only [ExceptT.run, nestedStorageSet] at h
  cases hs : Storage.set (withContractCtx baseCtx calleeId).storage st.store .persistent codec key value with
  | error err =>
    rw [hs] at h
    cases (Prod.mk.inj h).1
  | ok store =>
    rw [hs] at h
    have hEq : { st with store := store } = nextSt := (Prod.mk.inj h).2
    subst hEq
    exact (Storage.put_contract_data_effect _ _ _ _ _ _ hs).1

/-! ## 5. Composite `invokeWriteEmit` & `invokeTransferWriteEmit` Patterns -/

/-- Cross-contract call to `calleeId` that writes a persistent storage key and emits an event
(no token transfer). -/
def invokeWriteEmit {Key Value DecodeError : Type} (env : EnvState)
    (calleeId : Auth.ContractId) (func : String) (args : List RuntimeVal)
    (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError)
    (key : Key) (value : Value) (topic : String) (evData : RuntimeVal) : Result EnvState := do
  let res ← HostBridge.invokeContract env calleeId func args do
    nestedStorageSet env.ctx calleeId codec key value
    nestedEmitEvent calleeId [.symbol topic.toUTF8] evData
    pure .void
  ok res.2

theorem invokeWriteEmit_spec {Key Value DecodeError : Type} {env next : EnvState}
    {calleeId : Auth.ContractId} {func : String} {args : List RuntimeVal}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError}
    {key : Key} {value : Value} {topic : String} {evData : RuntimeVal}
    (h : invokeWriteEmit env calleeId func args codec key value topic evData = ok next) :
    next.ctx = env.ctx ∧
    (∀ slot, slot ≠ ⟨calleeId, .persistent, codec.encodeKey key⟩ →
      next.state.store slot = env.state.store slot) ∧
    (∀ tok, tok ≠ calleeId → ∀ p, sacBalOf tok next.state.store p = sacBalOf tok env.state.store p) ∧
    next.state.events.toList = env.state.events.toList ++
      [⟨calleeId, [.symbol topic.toUTF8], evData, false, true⟩] := by
  unfold invokeWriteEmit at h
  obtain ⟨⟨_, mid⟩, hInv, hRet⟩ := result_bind_ok h
  simp only [ok.injEq] at hRet; subst next
  obtain ⟨childSt, _, hRun, rfl⟩ := HostBridge.invokeContract_elim hInv
  obtain ⟨⟨⟩, s1, hSet, hRun⟩ := exceptState_bind_ok hRun
  obtain ⟨⟨⟩, s2, hEv, hPure⟩ := exceptState_bind_ok hRun
  dsimp only [ExceptT.run, nestedEmitEvent, Pure.pure, ExceptT.pure, StateT.pure] at hEv hPure
  have hS2 : { s1 with events := Events.publish s1.events calleeId [.symbol topic.toUTF8] evData } = s2 :=
    (Prod.mk.inj hEv).2
  have hCh : s2 = childSt := (Prod.mk.inj hPure).2
  subst hCh; subst hS2
  obtain ⟨hEv1, hSlot1⟩ := nestedStorageSet_elim hSet
  refine ⟨rfl, fun slot hNe => hSlot1 slot hNe, fun tok hNe p => ?_, ?_⟩
  · apply sacBalOf_eq_of_slot_eq
    apply hSlot1
    intro hEq
    exact hNe (congrArg Storage.Slot.contract hEq)
  · change (Events.publish s1.events calleeId [.symbol topic.toUTF8] evData).toList = _
    rw [Events.publish_spec, hEv1]
    rfl

/-- Cross-contract call to `calleeId` that executes an outgoing SAC transfer (`sender → dest`),
writes persistent storage, and emits an event. -/
def invokeTransferWriteEmit {Key Value DecodeError : Type} (env : EnvState)
    (calleeId : Auth.ContractId) (func : String) (args : List RuntimeVal)
    (tokenId : Auth.ContractId) (sender dest : StellarAsset.Address) (amt : Int)
    (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError)
    (key : Key) (value : Value) (topic : String) (evData : RuntimeVal) : Result EnvState := do
  let res ← HostBridge.invokeContract env calleeId func args do
    nestedSacTransfer env.ctx tokenId sender dest amt
    nestedStorageSet env.ctx calleeId codec key value
    nestedEmitEvent calleeId [.symbol topic.toUTF8] evData
    pure .void
  ok res.2

theorem invokeTransferWriteEmit_spec {Key Value DecodeError : Type} {env next : EnvState}
    {calleeId : Auth.ContractId} {func : String} {args : List RuntimeVal}
    {tokenId src dst : Auth.ContractId} {amt : Int}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError}
    {key : Key} {value : Value} {topic : String} {evData : RuntimeVal}
    (hTokDisj : tokenId ≠ calleeId)
    (h : invokeTransferWriteEmit env calleeId func args tokenId (.contract src) (.contract dst) amt
      codec key value topic evData = ok next) :
    next.ctx = env.ctx ∧
    0 ≤ amt ∧
    (src = dst → ∀ p, sacBalOf tokenId next.state.store p = sacBalOf tokenId env.state.store p) ∧
    (src ≠ dst →
      sacBalOf tokenId next.state.store src = sacBalOf tokenId env.state.store src - amt ∧
      sacBalOf tokenId next.state.store dst = sacBalOf tokenId env.state.store dst + amt ∧
      ∀ p, p ≠ src → p ≠ dst →
        sacBalOf tokenId next.state.store p = sacBalOf tokenId env.state.store p) ∧
    (∀ parties, parties.Nodup → src ∈ parties → dst ∈ parties →
      sumBalances tokenId next.state.store parties = sumBalances tokenId env.state.store parties) ∧
    (∀ otherTok, otherTok ≠ tokenId → otherTok ≠ calleeId → ∀ p,
      sacBalOf otherTok next.state.store p = sacBalOf otherTok env.state.store p) ∧
    (∀ slot, slot.durability ≠ .temporary →
      (∀ owner, slot ≠ ⟨tokenId, .persistent, SacContractBalance.key owner⟩) →
      slot ≠ ⟨calleeId, .persistent, codec.encodeKey key⟩ →
      next.state.store slot = env.state.store slot) ∧
    ∃ prior, next.state.events.toList = prior ++
      [⟨calleeId, [.symbol topic.toUTF8], evData, false, true⟩] := by
  unfold invokeTransferWriteEmit at h
  obtain ⟨⟨_, mid⟩, hInv, hRet⟩ := result_bind_ok h
  simp only [ok.injEq] at hRet; subst next
  obtain ⟨childSt, _, hRun, rfl⟩ := HostBridge.invokeContract_elim hInv
  obtain ⟨⟨⟩, s1, hTr, hRun⟩ := exceptState_bind_ok hRun
  obtain ⟨⟨⟩, s2, hSet, hRun⟩ := exceptState_bind_ok hRun
  obtain ⟨⟨⟩, s3, hEv, hPure⟩ := exceptState_bind_ok hRun
  dsimp only [ExceptT.run, nestedEmitEvent, Pure.pure, ExceptT.pure, StateT.pure] at hEv hPure
  have hS3 : { s2 with events := Events.publish s2.events calleeId [.symbol topic.toUTF8] evData } = s3 :=
    (Prod.mk.inj hEv).2
  have hCh : s3 = childSt := (Prod.mk.inj hPure).2
  subst hCh; subst hS3
  obtain ⟨hEv2, hSlot2⟩ := nestedStorageSet_elim hSet
  have hBalEff := nestedSacTransfer_balance_effect hTr
  have hSetPresTok : ∀ tok, tok ≠ calleeId → ∀ p, sacBalOf tok s2.store p = sacBalOf tok s1.store p := by
    intro tok hNe p
    apply sacBalOf_eq_of_slot_eq
    apply hSlot2
    intro hEq
    exact hNe (congrArg Storage.Slot.contract hEq)
  have hS2Tok := hSetPresTok tokenId hTokDisj
  refine ⟨rfl, hBalEff.1, fun hEq p => ?_, fun hNe => ?_, fun parties hNodup hS hD => ?_,
    fun otherTok hNe1 hNe2 p => ?_, fun slot hNT hNonSac hNonKey => ?_,
    ⟨s2.events.toList, ?_⟩⟩
  · change sacBalOf tokenId s2.store p = _
    rw [hS2Tok p]; exact hBalEff.2.1 hEq p
  · obtain ⟨h1, h2, h3⟩ := hBalEff.2.2 hNe
    exact ⟨by change sacBalOf tokenId s2.store src = _; rw [hS2Tok src]; exact h1,
           by change sacBalOf tokenId s2.store dst = _; rw [hS2Tok dst]; exact h2,
           fun p hp1 hp2 => by change sacBalOf tokenId s2.store p = _; rw [hS2Tok p]; exact h3 p hp1 hp2⟩
  · change sumBalances tokenId s2.store parties = _
    rw [sumBalances_congr fun p _ => hS2Tok p]
    simpa [LedgerState.pushAuthFrame] using nestedSacTransfer_conserves_sum hNodup hS hD hTr
  · change sacBalOf otherTok s2.store p = _
    rw [hSetPresTok otherTok hNe2 p]
    exact nestedSacTransfer_preserves_other_token hNe1 hTr p
  · change s2.store slot = _
    rw [hSlot2 slot hNonKey]
    exact nestedSacTransfer_preserves_non_sac_slots hTr slot hNT hNonSac
  · change (Events.publish s2.events calleeId [.symbol topic.toUTF8] evData).toList = _
    exact Events.publish_spec _ _ _ _

theorem okOrPanic_invokeWriteEmit {Key Value DecodeError : Type} (env : EnvState)
    (calleeId : Auth.ContractId) (func : String) (args : List RuntimeVal)
    (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError)
    (key : Key) (value : Value) (topic : String) (evData : RuntimeVal) :
    OkOrPanic (invokeWriteEmit env calleeId func args codec key value topic evData) :=
  okOrPanic_bind (okOrPanic_invokeContract _ _ _ _ _) (fun _ => Or.inl ⟨_, rfl⟩)

theorem okOrPanic_invokeTransferWriteEmit {Key Value DecodeError : Type} (env : EnvState)
    (calleeId : Auth.ContractId) (func : String) (args : List RuntimeVal)
    (tokenId : Auth.ContractId) (sender dest : StellarAsset.Address) (amt : Int)
    (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError)
    (key : Key) (value : Value) (topic : String) (evData : RuntimeVal) :
    OkOrPanic (invokeTransferWriteEmit env calleeId func args tokenId sender dest amt
      codec key value topic evData) :=
  okOrPanic_bind (okOrPanic_invokeContract _ _ _ _ _) (fun _ => Or.inl ⟨_, rfl⟩)

/-! ## Contract-scoped reads (`storageGetOn`) and nested `require_auth` -/

/-- Typed persistent storage read on a specific contract ID (the callee-side `storage().get`). -/
def storageGetOn {Key Value DecodeError : Type} (env : EnvState) (cid : Auth.ContractId)
    (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError)
    (key : Key) : Result (Option Value) :=
  HostBridge.storageGet (withContractEnv env cid) .persistent codec key

/-- Typed temporary storage read on a specific contract ID (the callee-side
`storage().temporary().get`). -/
def temporaryStorageGetOn {Key Value DecodeError : Type} (env : EnvState) (cid : Auth.ContractId)
    (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError)
    (key : Key) : Result (Option Value) :=
  HostBridge.storageGet (withContractEnv env cid) .temporary codec key

theorem okOrPanic_storageGetOn {Key Value DecodeError : Type}
    (env : EnvState) (cid : Auth.ContractId)
    (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError) (key : Key) :
    OkOrPanic (storageGetOn env cid codec key) := by
  dsimp only [storageGetOn, HostBridge.storageGet]
  split <;> [exact Or.inl ⟨_, rfl⟩; exact Or.inr rfl]

theorem okOrPanic_temporaryStorageGetOn {Key Value DecodeError : Type}
    (env : EnvState) (cid : Auth.ContractId)
    (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError) (key : Key) :
    OkOrPanic (temporaryStorageGetOn env cid codec key) := by
  dsimp only [temporaryStorageGetOn, HostBridge.storageGet]
  split <;> [exact Or.inl ⟨_, rfl⟩; exact Or.inr rfl]

/-- Frame: the read depends only on the storage context and the one slot it reads. -/
theorem storageGetOn_congr_slot {Key Value DecodeError : Type} {before after : EnvState}
    {cid : Auth.ContractId} {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError}
    {key : Key} (hCtx : after.ctx.storage = before.ctx.storage)
    (hSlot : after.state.store ⟨cid, .persistent, codec.encodeKey key⟩ =
      before.state.store ⟨cid, .persistent, codec.encodeKey key⟩) :
    storageGetOn after cid codec key = storageGetOn before cid codec key :=
  storageGet_congr_slot (by simp [withContractEnv, withContractCtx, hCtx]) hSlot

theorem storageGetOn_after_setOn {Key Value DecodeError : Type} {before after : EnvState}
    {cid : Auth.ContractId} {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError}
    {key : Key} {value : Value}
    (hSet : storageSetOn before cid codec key value = ok after)
    (hCodec : codec.decodeValue (codec.encodeValue value) = .ok value) :
    storageGetOn after cid codec key = ok (some value) := by
  unfold storageSetOn at hSet
  obtain ⟨mid, hWrite, hRet⟩ := result_bind_ok hSet
  simp only [ok.injEq] at hRet
  subst after
  have hCtx := storageSet_preserves_ctx hWrite
  unfold storageGetOn
  have hEnv : withContractEnv { before with state := mid.state } cid = mid := by
    cases mid; simp_all only [withContractEnv]
  rw [hEnv]
  exact storageGet_after_set hWrite hCodec

theorem storageGetOn_after_removeOn {Key Value DecodeError : Type} {before after : EnvState}
    {cid : Auth.ContractId} {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError}
    {key : Key} (hRemove : storageRemoveOn before cid codec key = ok after) :
    storageGetOn after cid codec key = ok none := by
  unfold storageRemoveOn at hRemove
  obtain ⟨mid, hWrite, hRet⟩ := result_bind_ok hRemove
  simp only [ok.injEq] at hRet
  subst after
  have hCtx := storageRemove_preserves_ctx hWrite
  unfold storageGetOn
  have hEnv : withContractEnv { before with state := mid.state } cid = mid := by
    cases mid; simp_all only [withContractEnv]
  rw [hEnv]
  exact storageGet_after_remove hWrite

/-- A write to another slot leaves the read unchanged. -/
theorem storageGetOn_after_setOn_other {Key Value DecodeError K₂ V₂ E₂ : Type}
    {before after : EnvState} {cid cid₂ : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError}
    {codec₂ : Storage.Codec K₂ RuntimeVal V₂ RuntimeVal E₂} {key : Key} {key₂ : K₂} {value₂ : V₂}
    (hSet : storageSetOn before cid₂ codec₂ key₂ value₂ = ok after)
    (hNe : (⟨cid, .persistent, codec.encodeKey key⟩ : Storage.Slot Auth.ContractId RuntimeVal) ≠
      ⟨cid₂, .persistent, codec₂.encodeKey key₂⟩) :
    storageGetOn after cid codec key = storageGetOn before cid codec key :=
  storageGetOn_congr_slot (by rw [storageSetOn_preserves_ctx hSet])
    (storageSetOn_preserves_other_slots hSet _ hNe)

/-- Frame: a temporary read depends only on the storage context and its temporary slot. -/
theorem temporaryStorageGetOn_congr_slot {Key Value DecodeError : Type}
    {before after : EnvState} {cid : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError} {key : Key}
    (hCtx : after.ctx.storage = before.ctx.storage)
    (hSlot : after.state.store ⟨cid, .temporary, codec.encodeKey key⟩ =
      before.state.store ⟨cid, .temporary, codec.encodeKey key⟩) :
    temporaryStorageGetOn after cid codec key = temporaryStorageGetOn before cid codec key :=
  storageGet_congr_slot (by simp [withContractEnv, withContractCtx, hCtx]) hSlot

/-- A successful temporary write is immediately observable through a temporary read. -/
theorem temporaryStorageGetOn_after_setOn {Key Value DecodeError : Type}
    {before after : EnvState} {cid : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError} {key : Key} {value : Value}
    (hSet : temporaryStorageSetOn before cid codec key value = ok after)
    (hCodec : codec.decodeValue (codec.encodeValue value) = .ok value) :
    temporaryStorageGetOn after cid codec key = ok (some value) := by
  unfold temporaryStorageSetOn at hSet
  obtain ⟨mid, hWrite, hRet⟩ := result_bind_ok hSet
  simp only [ok.injEq] at hRet
  subst after
  have hCtx := storageSet_preserves_ctx hWrite
  unfold temporaryStorageGetOn
  have hEnv : withContractEnv { before with state := mid.state } cid = mid := by
    cases mid
    simp_all only [withContractEnv]
  rw [hEnv]
  exact storageGet_after_set hWrite hCodec

/-- A successful temporary removal is immediately observable through a temporary read. -/
theorem temporaryStorageGetOn_after_removeOn {Key Value DecodeError : Type}
    {before after : EnvState} {cid : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError} {key : Key}
    (hRemove : temporaryStorageRemoveOn before cid codec key = ok after) :
    temporaryStorageGetOn after cid codec key = ok none := by
  unfold temporaryStorageRemoveOn at hRemove
  obtain ⟨mid, hWrite, hRet⟩ := result_bind_ok hRemove
  simp only [ok.injEq] at hRet
  subst after
  have hCtx := storageRemove_preserves_ctx hWrite
  unfold temporaryStorageGetOn
  have hEnv : withContractEnv { before with state := mid.state } cid = mid := by
    cases mid
    simp_all only [withContractEnv]
  rw [hEnv]
  exact storageGet_after_remove hWrite

/-- A temporary write to another slot leaves this temporary read unchanged. -/
theorem temporaryStorageGetOn_after_setOn_other {Key Value DecodeError K₂ V₂ E₂ : Type}
    {before after : EnvState} {cid cid₂ : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError}
    {codec₂ : Storage.Codec K₂ RuntimeVal V₂ RuntimeVal E₂}
    {key : Key} {key₂ : K₂} {value₂ : V₂}
    (hSet : temporaryStorageSetOn before cid₂ codec₂ key₂ value₂ = ok after)
    (hNe : (⟨cid, .temporary, codec.encodeKey key⟩ : Storage.Slot Auth.ContractId RuntimeVal) ≠
      ⟨cid₂, .temporary, codec₂.encodeKey key₂⟩) :
    temporaryStorageGetOn after cid codec key = temporaryStorageGetOn before cid codec key :=
  temporaryStorageGetOn_congr_slot (by rw [temporaryStorageSetOn_preserves_ctx hSet])
    (temporaryStorageSetOn_preserves_other_slots hSet _ hNe)

/-- An absent slot reads as `none` (whenever the read succeeds). -/
theorem storageGetOn_eq_none_of_slot_none {Key Value DecodeError : Type}
    {env : EnvState} {cid : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError} {k : Key}
    {opt : Option Value}
    (hNone : env.state.store ⟨cid, .persistent, codec.encodeKey k⟩ = none)
    (hGet : storageGetOn env cid codec k = ok opt) : opt = none := by
  unfold storageGetOn HostBridge.storageGet Storage.get at hGet
  cases hHas : Storage.has (withContractEnv env cid).ctx.storage
      (withContractEnv env cid).state.store .persistent codec k with
  | error e => simp [hHas, Result.fail_eq_vis] at hGet
  | ok b =>
    cases b
    · simp [hHas] at hGet; exact hGet.symm
    · exfalso
      unfold Storage.has at hHas
      simp only [withContractEnv, withContractCtx, Storage.Context.slot,
        SorobanLean.Host.Storage.has_contract_data_spec, SorobanLean.Host.Storage.valueAt, hNone,
        Option.map_none, Option.isSome_none] at hHas
      cases hEnf : SorobanLean.Host.Storage.enforce
          { currentContract := cid, footprint := env.ctx.storage.footprint,
            temporaryMinLiveUntil := env.ctx.storage.temporaryMinLiveUntil,
            persistentMinLiveUntil := env.ctx.storage.persistentMinLiveUntil }
          ⟨cid, .persistent, codec.encodeKey k⟩ .readOnly <;>
        simp [hEnf, Except.map] at hHas

/-- With the slot in the footprint, the read is exactly the decode of the stored value (a decode
error traps); the right-hand side no longer mentions the footprint. -/
theorem storageGetOn_eq_slot_decode {Key Value DecodeError : Type} (env : EnvState)
    (cid : Auth.ContractId) (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError)
    (key : Key)
    (hReadable : env.ctx.storage.footprint ⟨cid, .persistent, codec.encodeKey key⟩ = some .readOnly ∨
      env.ctx.storage.footprint ⟨cid, .persistent, codec.encodeKey key⟩ = some .readWrite) :
    storageGetOn env cid codec key =
      match env.state.store ⟨cid, .persistent, codec.encodeKey key⟩ with
      | none => ok none
      | some entry =>
          match codec.decodeValue entry.value with
          | .ok value => ok (some value)
          | .error _ => fail .panic := by
  rcases hReadable with hReadable | hReadable <;>
    simp [storageGetOn, storageGet, Storage.get, Storage.has,
      SorobanLean.Host.Storage.hasContractData,
      SorobanLean.Host.Storage.getContractData,
      SorobanLean.Host.Storage.valueAt,
      SorobanLean.Host.Storage.enforce,
      SorobanLean.Host.Storage.Access.permits,
      SorobanLean.Host.Storage.Context.slot,
      withContractEnv, withContractCtx, hReadable]
  all_goals
    cases hSlot : env.state.store ⟨cid, .persistent, codec.encodeKey key⟩ with
    | none => simp
    | some entry =>
        have hPure : (pure entry.value : Except SorobanLean.Host.Storage.Error RuntimeVal) =
            .ok entry.value := rfl
        cases hDecode : codec.decodeValue entry.value <;>
          simp [hDecode, hPure, Except.map, Except.mapError, Bind.bind, Except.bind]

/-- An absent slot inside the footprint reads as `none`. -/
theorem storageGetOn_empty_slot {Key Value DecodeError : Type} (env : EnvState)
    (cid : Auth.ContractId) (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError)
    (key : Key) (hAbsent : env.state.store ⟨cid, .persistent, codec.encodeKey key⟩ = none)
    (hReadable : env.ctx.storage.footprint ⟨cid, .persistent, codec.encodeKey key⟩ = some .readOnly ∨
      env.ctx.storage.footprint ⟨cid, .persistent, codec.encodeKey key⟩ = some .readWrite) :
    storageGetOn env cid codec key = ok none := by
  rw [storageGetOn_eq_slot_decode env cid codec key hReadable, hAbsent]

/-- A successful `storageSetOn` stores the encoded value in its slot, whatever was there. -/
theorem storageSetOn_writes_value {Key Value DecodeError : Type}
    {env next : EnvState} {cid : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError} {key : Key} {value : Value}
    (hWrite : storageSetOn env cid codec key value = ok next) :
    SorobanLean.Host.Storage.valueAt next.state.store ⟨cid, .persistent, codec.encodeKey key⟩ =
      some (codec.encodeValue value) := by
  unfold storageSetOn at hWrite
  obtain ⟨after, hSet, hRet⟩ := result_bind_ok hWrite
  simp only [ok.injEq] at hRet
  subst next
  unfold HostBridge.storageSet at hSet
  obtain ⟨store, hPut, hAfter⟩ := HostBridge.liftStorageError_env_ok hSet
  subst after
  have hValue := (SorobanLean.Host.Storage.put_contract_data_effect
    (withContractEnv env cid).ctx.storage env.state.store store
    .persistent (codec.encodeKey key) (codec.encodeValue value) hPut).1
  simpa only [withContractEnv, withContractCtx, SorobanLean.Host.Storage.Context.slot] using hValue

/-- A successful temporary write stores the encoded value in its temporary slot. -/
theorem temporaryStorageSetOn_writes_value {Key Value DecodeError : Type}
    {env next : EnvState} {cid : Auth.ContractId}
    {codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError} {key : Key} {value : Value}
    (hWrite : temporaryStorageSetOn env cid codec key value = ok next) :
    SorobanLean.Host.Storage.valueAt next.state.store ⟨cid, .temporary, codec.encodeKey key⟩ =
      some (codec.encodeValue value) := by
  unfold temporaryStorageSetOn at hWrite
  obtain ⟨after, hSet, hRet⟩ := result_bind_ok hWrite
  simp only [ok.injEq] at hRet
  subst next
  unfold HostBridge.storageSet at hSet
  obtain ⟨store, hPut, hAfter⟩ := HostBridge.liftStorageError_env_ok hSet
  subst after
  have hValue := (SorobanLean.Host.Storage.put_contract_data_effect
    (withContractEnv env cid).ctx.storage env.state.store store
    .temporary (codec.encodeKey key) (codec.encodeValue value) hPut).1
  simpa only [withContractEnv, withContractCtx, SorobanLean.Host.Storage.Context.slot] using hValue

/-- `require_auth` inside a nested call frame (the `ExceptT`/`StateM` monad of `LedgerState.call`
bodies): authorizes `who` against the current frame, leaving state unchanged on failure. -/
def nestedRequireAuth (baseCtx : LedgerState.Context) (who : StellarAsset.Address) :
    ExceptT HostError (StateM LedgerState.State) Unit := fun st =>
  match LedgerState.authorizeAddress baseCtx st who.toStrKey .current with
  | .ok nextSt => (.ok (), nextSt)
  | .error e => (.error e, st)

theorem nestedRequireAuth_elim {baseCtx : LedgerState.Context} {who : StellarAsset.Address}
    {st nextSt : LedgerState.State}
    (h : (nestedRequireAuth baseCtx who).run st = (.ok (), nextSt)) :
    LedgerState.authorizeAddress baseCtx st who.toStrKey .current = .ok nextSt ∧
    nextSt.events = st.events ∧
    (∀ slot, slot.durability ≠ .temporary → nextSt.store slot = st.store slot) := by
  dsimp only [ExceptT.run, nestedRequireAuth] at h
  cases hA : LedgerState.authorizeAddress baseCtx st who.toStrKey .current with
  | error => rw [hA] at h; cases (Prod.mk.inj h).1
  | ok s =>
    rw [hA] at h; obtain ⟨_, rfl⟩ := Prod.mk.inj h
    exact ⟨rfl, LedgerState.authorizeAddress_preserves_events hA, fun slot hNT =>
      LedgerState.authorizeAddress_preserves_non_nonce_slots hA slot fun key hKey =>
        hNT (hKey ▸ LedgerState.nonceSlot_durability key)⟩

/-- A rejected nested `require_auth` leaves the state unchanged. -/
theorem nestedRequireAuth_error {baseCtx : LedgerState.Context} {who : StellarAsset.Address}
    {st : LedgerState.State} {e : HostError}
    (hA : LedgerState.authorizeAddress baseCtx st who.toStrKey .current = .error e) :
    (nestedRequireAuth baseCtx who).run st = (.error e, st) := by
  simp [ExceptT.run, nestedRequireAuth, hA]

/-! ## 5. Dispatch Action Lifting & Formal Cross-Contract Bridge -/

/-- Lift a frame-balanced host `Dispatch.Action` into Aeneas `Result` over `EnvState`.
Any `HostError` traps as `.fail .panic`, matching strict Soroban host calls. -/
def liftDispatch {α : Type} (act : Dispatch.Action α) (env : EnvState) :
    Result (α × EnvState) :=
  let (res, st) := act.run env.state
  liftHost (res.map (·, { env with state := st }))

/-- Lift a frame-balanced host `Dispatch.Action` into Aeneas `Result` with Soroban
`try_call` error recovery: recoverable `HostError`s become `.ok (.error InvokeError, nextEnv)`,
while non-recoverable host errors (`InternalError`, `ExceededLimit`, `unsupportedValue`)
still trap as `.fail .panic`. -/
def liftDispatchRecoverable {α : Type} (act : Dispatch.Action α) (env : EnvState) :
    Result (Except InvokeError α × EnvState) :=
  match act.run env.state with
  | (.ok val, st) => ok (.ok val, { env with state := st })
  | (.error err, st) =>
    match HostError.recoveryCode err with
    | some _ => ok (.error (InvokeError.ofHostError err), { env with state := st })
    | none => fail .panic

/-- Run a `Dispatch.Action` transactionally against `EnvState` via `LedgerState.runTx`,
rolling back to `rollbackChild env.state failed` on error. -/
def runTxEnv {β : Type} (act : Dispatch.Action β) (env : EnvState) :
    Except HostError β × EnvState :=
  let (rv, st) := LedgerState.runTx act.toLedger env.state
  (rv, { env with state := st })

/-- Convert a `SorobanLeanAeneas.InvokeError` into the corresponding `ScError`
produced by `HostError.recoveryCode`. -/
def InvokeError.toScError : InvokeError → ScError
  | .contract code => ⟨0, code⟩
  | .abort => ⟨2, 6⟩

/-- Embed `SorobanLeanAeneas.InvokeError` into `TypedInvocation.InvokeError`. -/
def InvokeError.toTyped : InvokeError → TypedInvocation.InvokeError
  | .abort => .abort
  | .contract code => .contract code

private theorem recoveryCode_toScError {err : HostError} {sc : ScError}
    (hRec : HostError.recoveryCode err = some sc) :
    InvokeError.toScError (InvokeError.ofHostError err) = sc := by
  cases err with
  | contractError code =>
    simp only [HostError.recoveryCode, Option.some.injEq] at hRec
    subst hRec
    rfl
  | unsupportedValue =>
    simp [HostError.recoveryCode] at hRec
  | hostError kind code =>
    by_cases hk : kind = 0
    · simp only [HostError.recoveryCode, hk, ↓reduceIte, Option.some.injEq] at hRec
      subst hRec
      simp [InvokeError.ofHostError, HostError.recoveryCode, hk, InvokeError.toScError]
    · by_cases hbad : code = 7 ∨ code = 5 ∧ (kind = 3 ∨ kind = 7)
      · simp [HostError.recoveryCode, hk, hbad] at hRec
      · simp only [HostError.recoveryCode, hk, ↓reduceIte, hbad, Option.some.injEq] at hRec
        subst hRec
        simp [InvokeError.ofHostError, HostError.recoveryCode, hk, hbad, InvokeError.toScError]

theorem liftDispatch_ok_iff {α : Type} {act : Dispatch.Action α} {env next : EnvState} {val : α} :
    liftDispatch act env = ok (val, next) ↔
      ∃ st, act.run env.state = (.ok val, st) ∧ next = { env with state := st } := by
  unfold liftDispatch liftHost
  cases h : act.run env.state with
  | mk res st =>
    cases res with
    | error e => simp [Except.map, Result.fail_eq_vis]
    | ok v =>
      simp only [Except.map, ok.injEq, Prod.mk.injEq, Except.ok.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨st, ⟨rfl, rfl⟩, rfl⟩
      · rintro ⟨st', ⟨rfl, rfl⟩, rfl⟩
        exact ⟨rfl, rfl⟩

theorem liftDispatch_preserves_ctx {α : Type} {act : Dispatch.Action α}
    {env next : EnvState} {val : α}
    (h : liftDispatch act env = ok (val, next)) :
    next.ctx = env.ctx := by
  obtain ⟨_, _, rfl⟩ := liftDispatch_ok_iff.mp h
  rfl

theorem liftDispatchRecoverable_preserves_ctx {α : Type} {act : Dispatch.Action α}
    {env next : EnvState} {res : Except InvokeError α}
    (h : liftDispatchRecoverable act env = ok (res, next)) :
    next.ctx = env.ctx := by
  unfold liftDispatchRecoverable at h
  cases hRun : act.run env.state with
  | mk out st =>
    cases out with
    | ok v =>
      simp only [hRun, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      rfl
    | error e =>
      simp only [hRun] at h
      cases hRec : HostError.recoveryCode e with
      | none => simp [hRec, Result.fail_eq_vis] at h
      | some sc =>
        simp only [hRec, ok.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        rfl

/-- `liftDispatchRecoverable (Dispatch.invoke ...)` coincides exactly with `HostBridge.tryInvokeContract`
once dispatch preflight succeeds. -/
theorem liftDispatchRecoverable_invoke_eq
    (registry : Dispatch.Registry) (env : EnvState) (target : Dispatch.Target)
    {body : Dispatch.Action RuntimeVal}
    (hPrep : Dispatch.prepare registry env.ctx env.state target = .ok body) :
    liftDispatchRecoverable (Dispatch.invoke registry env.ctx target) env =
      tryInvokeContract env target.contract target.function target.args
        (fun s => (Dispatch.exitResult (body.run s).1, (body.run s).2)) := by
  unfold liftDispatchRecoverable Dispatch.invoke tryInvokeContract
  simp only [hPrep]
  rw [Dispatch.enter_eq_call env.state target body (SorobanLean.SDK.CrossContract.prepared_reentry hPrep)]
  cases LedgerState.call LedgerState.ReentryMode.prohibited target.contract target.function
      target.args (fun s => (Dispatch.exitResult (body.run s).1, (body.run s).2)) env.state with
  | mk out st =>
    cases out with
    | ok val => rfl
    | error err => cases HostError.recoveryCode err <;> rfl

/-- Formal bridge theorem: lifting `SorobanLean.SDK.CrossContract.strict` agrees with
`HostBridge.invokeContract` followed by caller-side typed decoding once dispatch
preflight succeeds. -/
theorem liftDispatch_strict_eq
    {α δ : Type} (registry : Dispatch.Registry) (env : EnvState) (target : Dispatch.Target)
    (decode : RuntimeVal → Except δ α) (panic : HostError)
    {body : Dispatch.Action RuntimeVal}
    (hPrep : Dispatch.prepare registry env.ctx env.state target = .ok body) :
    liftDispatch (SorobanLean.SDK.CrossContract.strict registry env.ctx target decode panic) env =
      (do
        let (raw, env1) ← invokeContract env target.contract target.function target.args
          (fun s => (Dispatch.exitResult (body.run s).1, (body.run s).2))
        match decode raw with
        | .ok val => ok (val, env1)
        | .error _ => fail .panic) := by
  let execBody : ExceptT HostError (StateM LedgerState.State) RuntimeVal :=
    fun s => (Dispatch.exitResult (body.run s).1, (body.run s).2)
  unfold liftDispatch SorobanLean.SDK.CrossContract.strict Dispatch.invoke invokeContract
  simp only [hPrep]
  rw [Dispatch.enter_eq_call env.state target body (SorobanLean.SDK.CrossContract.prepared_reentry hPrep)]
  cases hCall : LedgerState.call .prohibited target.contract target.function target.args execBody env.state with
  | mk out st =>
    cases out with
    | error err =>
      simp [liftHost, Except.map, Except.bind]
    | ok raw =>
      simp only [liftHost, Except.map, Except.bind, bind_ok]
      cases hDec : decode raw <;> simp [Except.mapError, hDec]

theorem liftDispatch_strict_prepare_error
    {α δ : Type} (registry : Dispatch.Registry) (env : EnvState) (target : Dispatch.Target)
    (decode : RuntimeVal → Except δ α) (panic err : HostError)
    (hPrep : Dispatch.prepare registry env.ctx env.state target = .error err) :
    liftDispatch (SorobanLean.SDK.CrossContract.strict registry env.ctx target decode panic) env =
      .fail .panic := by
  simp [liftDispatch, SorobanLean.SDK.CrossContract.strict, Dispatch.invoke, hPrep, liftHost, Except.map,
    Except.bind]

/-- Formal bridge theorem: lifting `SorobanLean.SDK.CrossContract.attempt` agrees with
`HostBridge.tryInvokeContract` followed by caller-side `TryResult` decoding and
`InvokeError` conversion once dispatch preflight succeeds. -/
theorem liftDispatch_attempt_eq
    {α δ ε : Type} (registry : Dispatch.Registry) (env : EnvState) (target : Dispatch.Target)
    (decode : RuntimeVal → Except δ α)
    (error : ScError → Except TypedInvocation.InvokeError ε)
    {body : Dispatch.Action RuntimeVal}
    (hPrep : Dispatch.prepare registry env.ctx env.state target = .ok body) :
    liftDispatch (SorobanLean.SDK.CrossContract.attempt registry env.ctx target decode error) env =
      (do
        let (res, env1) ← tryInvokeContract env target.contract target.function target.args
          (fun s => (Dispatch.exitResult (body.run s).1, (body.run s).2))
        match res with
        | .ok raw => ok (.ok (decode raw), env1)
        | .error invErr => ok (.error (error (InvokeError.toScError invErr)), env1)) := by
  let execBody : ExceptT HostError (StateM LedgerState.State) RuntimeVal :=
    fun s => (Dispatch.exitResult (body.run s).1, (body.run s).2)
  have hOrdinary :
      ∀ val st,
        LedgerState.call .prohibited target.contract target.function target.args execBody env.state =
          (.ok val, st) →
        ∀ sc, val ≠ .error sc := by
    intro val st hCall sc hEq
    subst hEq
    have okInv : (Dispatch.invoke registry env.ctx target).run env.state = (.ok (.error sc), st) := by
      simp only [Dispatch.invoke, hPrep]
      rw [Dispatch.enter_eq_call env.state target body (SorobanLean.SDK.CrossContract.prepared_reentry hPrep)]
      exact hCall
    exact SorobanLean.SDK.CrossContract.ordinary_return okInv sc rfl
  unfold liftDispatch SorobanLean.SDK.CrossContract.attempt Dispatch.tryInvoke Dispatch.invoke tryInvokeContract
  simp only [hPrep]
  rw [Dispatch.enter_eq_call env.state target body (SorobanLean.SDK.CrossContract.prepared_reentry hPrep)]
  cases hCall : LedgerState.call .prohibited target.contract target.function target.args execBody env.state with
  | mk out st =>
    cases out with
    | ok raw =>
      have hNe := hOrdinary raw st hCall
      simp only [Dispatch.recover, Except.map, liftHost, bind_ok]
      cases raw with
      | error sc => exact False.elim (hNe sc rfl)
      | _ => simp [TypedInvocation.convert]
    | error err =>
      cases hRec : HostError.recoveryCode err with
      | none =>
        simp [Dispatch.recover, hRec, Except.map, liftHost]
      | some sc =>
        have hSc : InvokeError.toScError (InvokeError.ofHostError err) = sc :=
          recoveryCode_toScError hRec
        simp [Dispatch.recover, hRec, Except.map, liftHost,
          TypedInvocation.convert, hSc]

theorem liftDispatch_attempt_prepare_error
    {α δ ε : Type} (registry : Dispatch.Registry) (env : EnvState) (target : Dispatch.Target)
    (decode : RuntimeVal → Except δ α)
    (error : ScError → Except TypedInvocation.InvokeError ε)
    {err : HostError}
    (hPrep : Dispatch.prepare registry env.ctx env.state target = .error err) :
    liftDispatch (SorobanLean.SDK.CrossContract.attempt registry env.ctx target decode error) env =
      match err.recoveryCode with
      | some sc => ok (Except.error (error sc), env)
      | none => .fail .panic := by
  simp only [liftDispatch, SorobanLean.SDK.CrossContract.attempt, Dispatch.tryInvoke, Dispatch.invoke,
    hPrep, Dispatch.recover]
  cases hRec : err.recoveryCode with
  | none => simp [liftHost, Except.map]
  | some sc => simp [liftHost, Except.map, TypedInvocation.convert]

/-- From `SorobanLean.SDK.CrossContract.prepared_reentry`: if `env.ctx.contractId` already
occupies a contract frame on `env.state.activeFrames`, a prepared `.prohibited`
cross-contract call target must be a different contract (`target.contract ≠ env.ctx.contractId`). -/
theorem prepared_non_self
    {registry : Dispatch.Registry} {env : EnvState} {target : Dispatch.Target}
    {body : Dispatch.Action RuntimeVal}
    (hPrep : Dispatch.prepare registry env.ctx env.state target = .ok body)
    (hCallerFrame : (LedgerState.reentryDistance env.state.activeFrames env.ctx.contractId).isSome) :
    target.contract ≠ env.ctx.contractId := by
  intro hEq
  have hCheck := SorobanLean.SDK.CrossContract.prepared_reentry hPrep
  rw [hEq] at hCheck
  unfold LedgerState.checkReentry at hCheck
  cases hDist : LedgerState.reentryDistance env.state.activeFrames env.ctx.contractId with
  | none => simp [hDist] at hCallerFrame
  | some d => simp [hDist] at hCheck

/-- Host `Dispatch.Action.put` scoped to `ctx.forContract target.contract` preserves
every storage slot whose owner is not `target.contract`. -/
theorem dispatch_put_preserves_other_contracts
    (ctx : LedgerState.Context) (targetId : Auth.ContractId)
    (dur : SorobanLean.Host.Storage.Durability) (key val : RuntimeVal)
    (s : LedgerState.State)
    (slot : SorobanLean.Host.Storage.Slot Auth.ContractId RuntimeVal)
    (hNe : slot.contract ≠ targetId) :
    ((Dispatch.Action.put (ctx.forContract targetId) dur key val).run s).2.store slot = s.store slot := by
  simp only [Dispatch.Action.put]
  cases hPut : LedgerState.putContractData (ctx.forContract targetId) s dur key val with
  | error _ => rfl
  | ok s' =>
    simp only
    unfold LedgerState.putContractData ContractTtl.putContractDataVal at hPut
    cases hVal : ContractTtl.validatePutContractData (ctx.forContract targetId).ttlContext
        s.contractTtl dur key val with
    | error _ =>
      simp [hVal, Bind.bind, Except.bind, Except.mapError] at hPut
    | ok _ =>
      simp only [hVal, Bind.bind, Except.bind] at hPut
      cases hSt : SorobanLean.Host.Storage.putContractData (ctx.forContract targetId).storage
          s.store dur key val with
      | error _ => simp [hSt, Except.mapError] at hPut
      | ok store' =>
        simp only [hSt, Except.mapError, Pure.pure, Except.pure, Except.ok.injEq] at hPut
        subst hPut
        have hEff := SorobanLean.Host.Storage.put_contract_data_effect _ _ _ _ _ _ hSt
        apply hEff.2.2 slot
        intro hEq
        apply hNe
        simpa [LedgerState.Context.forContract, SorobanLean.Host.Storage.Context.slot] using
          congrArg SorobanLean.Host.Storage.Slot.contract hEq

/-- Caller storage isolation from `SorobanLean.SDK.CrossContract.prepared_reentry`:
if `env.ctx.contractId` is on `env.state.activeFrames` and a prepared cross-contract
callee only mutates `target.contract`'s own storage slots, then no outcome of
executing `Dispatch.invoke registry env.ctx target` (success, recoverable rollback,
or failure) can modify any caller storage slot `slot` with `slot.contract = env.ctx.contractId`. -/
theorem crossCall_preserves_caller_storage
    (registry : Dispatch.Registry) (env : EnvState) (target : Dispatch.Target)
    {body : Dispatch.Action RuntimeVal}
    (hPrep : Dispatch.prepare registry env.ctx env.state target = .ok body)
    (hCallerFrame : (LedgerState.reentryDistance env.state.activeFrames env.ctx.contractId).isSome)
    (hBodyScoped : ∀ s slot, slot.contract ≠ target.contract →
      (body.run s).2.store slot = s.store slot)
    (slot : SorobanLean.Host.Storage.Slot Auth.ContractId RuntimeVal)
    (hCallerSlot : slot.contract = env.ctx.contractId) :
    ((Dispatch.invoke registry env.ctx target).run env.state).2.store slot =
      env.state.store slot := by
  have hNonSelf : target.contract ≠ env.ctx.contractId :=
    prepared_non_self hPrep hCallerFrame
  have hNotCallee : slot.contract ≠ target.contract :=
    fun h => hNonSelf (hCallerSlot ▸ h).symm
  unfold Dispatch.invoke Dispatch.enter Dispatch.finish
  simp only [hPrep]
  cases hExit : Dispatch.exitResult (body.run (LedgerState.pushAuthFrame target env.state)).1 with
  | error _ =>
    simp [LedgerState.rollbackChild]
  | ok _ =>
    simp only [LedgerState.popAuthFrame]
    exact hBodyScoped (LedgerState.pushAuthFrame target env.state) slot hNotCallee

/-- Corollary of `crossCall_preserves_caller_storage` lifted via `liftDispatch` for
both `strict` and `attempt`: any non-panicking `liftDispatch` call preserves every
caller storage slot `env.ctx.storage.slot dur key`. -/
theorem liftDispatch_crossCall_preserves_caller_storage
    {α : Type} (registry : Dispatch.Registry) (env next : EnvState) (target : Dispatch.Target)
    {body : Dispatch.Action RuntimeVal}
    (hPrep : Dispatch.prepare registry env.ctx env.state target = .ok body)
    (hCallerFrame : (LedgerState.reentryDistance env.state.activeFrames env.ctx.contractId).isSome)
    (hBodyScoped : ∀ s slot, slot.contract ≠ target.contract →
      (body.run s).2.store slot = s.store slot)
    {act : Dispatch.Action α}
    (hState : (act.run env.state).2 = ((Dispatch.invoke registry env.ctx target).run env.state).2)
    {val : α} (hOk : liftDispatch act env = ok (val, next))
    (dur : SorobanLean.Host.Storage.Durability) (key : RuntimeVal) :
    next.state.store (env.ctx.storage.slot dur key) =
      env.state.store (env.ctx.storage.slot dur key) := by
  obtain ⟨st, hRun, rfl⟩ := liftDispatch_ok_iff.mp hOk
  have hSt : st = ((Dispatch.invoke registry env.ctx target).run env.state).2 := by
    have := congrArg Prod.snd hRun
    exact this.symm.trans hState
  rw [hSt]
  exact crossCall_preserves_caller_storage registry env target hPrep hCallerFrame hBodyScoped
    (env.ctx.storage.slot dur key) rfl

/-- Lift `SorobanLean.SDK.CrossContract.strict_preserves` to `EnvState` invariants stable under `Rollback`. -/
theorem strict_preserves_env
    {α β δ : Type} (registry : Dispatch.Registry) (target : Dispatch.Target) (env : EnvState)
    (decode : RuntimeVal → Except δ α) (panic : HostError)
    (resume : α → Dispatch.Action β)
    (inv : EnvState → Prop)
    (post : EnvState → RuntimeVal → EnvState → Prop)
    (callee : SorobanLean.SDK.CrossContract.Satisfies registry env.ctx target
      (fun s => inv { env with state := s })
      (fun s val t => post { env with state := s } val { env with state := t }))
    (rollback : ∀ u w, inv u → LedgerState.Rollback u.state w → inv { u with state := w })
    (success : ∀ u val w x result out,
      u.ctx = env.ctx → w.ctx = env.ctx →
      inv u → post u val w → decode val = .ok x →
      (resume x).run w.state = (.ok result, out) →
      inv { env with state := out })
    (initial : inv env) :
    inv (runTxEnv ((SorobanLean.SDK.CrossContract.strict registry env.ctx target decode panic).bind resume) env).2 := by
  let invS : LedgerState.State → Prop := fun st => inv { env with state := st }
  let postS : LedgerState.State → RuntimeVal → LedgerState.State → Prop :=
    fun s val t => post { env with state := s } val { env with state := t }
  change invS (LedgerState.runTx
    ((SorobanLean.SDK.CrossContract.strict registry env.ctx target decode panic).bind resume).toLedger env.state).2
  apply SorobanLean.SDK.CrossContract.strict_preserves decode panic resume invS postS callee
  · intro u w hu hRoll
    exact rollback { env with state := u } w hu hRoll
  · intro u val w x result out hu hpost hdec hrun
    exact success { env with state := u } val { env with state := w } x result out
      rfl rfl hu hpost hdec hrun
  · exact initial

/-- Lift `SorobanLean.SDK.CrossContract.attempt_preserves` to `EnvState` invariants stable under `Rollback`. -/
theorem attempt_preserves_env
    {α β δ ε : Type} (registry : Dispatch.Registry) (target : Dispatch.Target) (env : EnvState)
    (decode : RuntimeVal → Except δ α)
    (error : ScError → Except TypedInvocation.InvokeError ε)
    (resume : TypedInvocation.TryResult α δ ε → Dispatch.Action β)
    (inv : EnvState → Prop)
    (post : EnvState → RuntimeVal → EnvState → Prop)
    (callee : SorobanLean.SDK.CrossContract.Satisfies registry env.ctx target
      (fun s => inv { env with state := s })
      (fun s val t => post { env with state := s } val { env with state := t }))
    (rollback : ∀ u w, inv u → LedgerState.Rollback u.state w → inv { u with state := w })
    (success : ∀ u val w result out,
      u.ctx = env.ctx → w.ctx = env.ctx →
      inv u → post u val w →
      (resume (.ok (decode val))).run w.state = (.ok result, out) →
      inv { env with state := out })
    (recovered : ∀ w code result out,
      w.ctx = env.ctx → inv w →
      (resume (.error (error code))).run w.state = (.ok result, out) →
      inv { env with state := out })
    (initial : inv env) :
    inv (runTxEnv ((SorobanLean.SDK.CrossContract.attempt registry env.ctx target decode error).bind resume) env).2 := by
  let invS : LedgerState.State → Prop := fun st => inv { env with state := st }
  let postS : LedgerState.State → RuntimeVal → LedgerState.State → Prop :=
    fun s val t => post { env with state := s } val { env with state := t }
  change invS (LedgerState.runTx
    ((SorobanLean.SDK.CrossContract.attempt registry env.ctx target decode error).bind resume).toLedger env.state).2
  apply SorobanLean.SDK.CrossContract.attempt_preserves decode error resume invS postS callee
  · intro u w hu hRoll
    exact rollback { env with state := u } w hu hRoll
  · intro u val w result out hu hpost hrun
    exact success { env with state := u } val { env with state := w } result out
      rfl rfl hu hpost hrun
  · intro w code result out hw hrun
    exact recovered { env with state := w } code result out rfl hw hrun
  · exact initial

/-- Aeneas `liftDispatch` corollary of `strict_preserves_env` for non-panicking completions. -/
theorem liftDispatch_strict_preserves_env
    {α β δ : Type} (registry : Dispatch.Registry) (target : Dispatch.Target)
    {env next : EnvState} {result : β}
    (decode : RuntimeVal → Except δ α) (panic : HostError)
    (resume : α → Dispatch.Action β)
    (inv : EnvState → Prop)
    (post : EnvState → RuntimeVal → EnvState → Prop)
    (callee : SorobanLean.SDK.CrossContract.Satisfies registry env.ctx target
      (fun s => inv { env with state := s })
      (fun s val t => post { env with state := s } val { env with state := t }))
    (rollback : ∀ u w, inv u → LedgerState.Rollback u.state w → inv { u with state := w })
    (success : ∀ u val w x result' out,
      u.ctx = env.ctx → w.ctx = env.ctx →
      inv u → post u val w → decode val = .ok x →
      (resume x).run w.state = (.ok result', out) →
      inv { env with state := out })
    (initial : inv env)
    (hOk : liftDispatch
      ((SorobanLean.SDK.CrossContract.strict registry env.ctx target decode panic).bind resume) env =
      ok (result, next)) :
    inv next := by
  obtain ⟨st, hRun, rfl⟩ := liftDispatch_ok_iff.mp hOk
  have hTx := strict_preserves_env registry target env decode panic resume inv post
    callee rollback success initial
  simpa [runTxEnv, LedgerState.runTx, Dispatch.Action.toLedger, ExceptT.run, hRun] using hTx

/-- Aeneas `liftDispatch` corollary of `attempt_preserves_env` for non-panicking completions. -/
theorem liftDispatch_attempt_preserves_env
    {α β δ ε : Type} (registry : Dispatch.Registry) (target : Dispatch.Target)
    {env next : EnvState} {result : β}
    (decode : RuntimeVal → Except δ α)
    (error : ScError → Except TypedInvocation.InvokeError ε)
    (resume : TypedInvocation.TryResult α δ ε → Dispatch.Action β)
    (inv : EnvState → Prop)
    (post : EnvState → RuntimeVal → EnvState → Prop)
    (callee : SorobanLean.SDK.CrossContract.Satisfies registry env.ctx target
      (fun s => inv { env with state := s })
      (fun s val t => post { env with state := s } val { env with state := t }))
    (rollback : ∀ u w, inv u → LedgerState.Rollback u.state w → inv { u with state := w })
    (success : ∀ u val w result' out,
      u.ctx = env.ctx → w.ctx = env.ctx →
      inv u → post u val w →
      (resume (.ok (decode val))).run w.state = (.ok result', out) →
      inv { env with state := out })
    (recovered : ∀ w code result' out,
      w.ctx = env.ctx → inv w →
      (resume (.error (error code))).run w.state = (.ok result', out) →
      inv { env with state := out })
    (initial : inv env)
    (hOk : liftDispatch
      ((SorobanLean.SDK.CrossContract.attempt registry env.ctx target decode error).bind resume) env =
      ok (result, next)) :
    inv next := by
  obtain ⟨st, hRun, rfl⟩ := liftDispatch_ok_iff.mp hOk
  have hTx := attempt_preserves_env registry target env decode error resume inv post
    callee rollback success recovered initial
  simpa [runTxEnv, LedgerState.runTx, Dispatch.Action.toLedger, ExceptT.run, hRun] using hTx

end SorobanLeanAeneas.CrossContract

#assert_module_standard_axioms
