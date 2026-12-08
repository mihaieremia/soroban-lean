import Aeneas
import SorobanLean
import SorobanLeanAeneas.Types
import SorobanLeanAeneas.ResultLemmas
import SorobanLeanAeneas.HostBridge
import SorobanLeanAeneas.SacConservation
import SorobanLeanAeneas.CrossContract
import SorobanLeanAeneas.ConcreteWitness
import SorobanLeanAeneas.Tactics
import SorobanLeanAeneas.Audit

/-! # Reusable Soroban Security Pattern Machines

Contract-agnostic formal security patterns over `SorobanLean.Host.LedgerState` and
`SorobanLeanAeneas.{HostBridge,SacConservation,CrossContract,ConcreteWitness}`, proved using
the domain tactics from `SorobanLeanAeneas.Tactics`:

1. **`ReentrancyGuard`**:
   Parameterized `.temporary`-storage reentrancy lock `withReentrancyGuard` checking that
   `(ctx.contractId, .temporary, guardKey)` is absent or `.bool false`, writing `.bool true`,
   executing `body`, and deleting `(ctx.contractId, .temporary, guardKey)` on completion.
   Proves immediate reentrant call blocking, lock clearance on `.ok` (enabling sequential calls),
   non-temporary (`.persistent` and `.instance`) storage frame preservation, and a concrete
   non-vacuity witness.
2. **`BalanceDelta`**:
   Parameterized SAC balance-delta execution envelope `withBalanceDelta` reading `balBefore` on
   `vaultAddr`, executing `body`, reading `balAfter`, enforcing `0 ≤ balAfter - balBefore`, and
   transferring `refund := refundAmount (balAfter - balBefore)` (`0 ≤ refund ≤ balAfter - balBefore`)
   from `vaultAddr` to `refundTo` when `0 < refund`. Proves `balanceDelta_protects_preExisting_reserves`
   (`vaultBalance_final ≥ balBefore` plus multi-party SAC balance conservation) and a concrete
   callback + refund non-vacuity witness.
3. **`ProtocolMachine`**:
   Generic multi-step adversarial trace induction framework (`execStep`, `execTrace`,
   `execBatchAtomic`, `execTraceResilient`), proving `execTrace_preserves_invariant`, atomic
   batch rollback, **`noExternalDrain_trace_master`** (bounding cumulative authorized net outflow
   and proving zero unbacked protocol drain across arbitrary multi-step adversarial traces), and
   a concrete multi-step non-vacuity witness.
-/

namespace SorobanLeanAeneas.Patterns

open Aeneas Aeneas.Std Result
open SorobanLean.Host
open SorobanLean.SDK
open SorobanLeanAeneas.HostBridge
open SorobanLeanAeneas.SacConservation
open SorobanLeanAeneas.CrossContract
open SorobanLeanAeneas.ConcreteWitness
open SorobanLeanAeneas.Tactics

/-! ## 1. `ReentrancyGuard` -/

namespace ReentrancyGuard

/-- Contract error raised when a reentrant invocation hits an active `.temporary` guard lock. -/
def reentrancyLockedError : HostError := .contractError 1

/-- Canonical `.temporary` storage slot for `guardKey` under `ctx.contractId`. -/
def guardSlot (ctx : LedgerState.Context) (guardKey : RuntimeVal) :
    SorobanLean.Host.Storage.Slot Auth.ContractId RuntimeVal :=
  ⟨ctx.contractId, .temporary, guardKey⟩

@[simp] theorem storage_slot_temp_eq_guardSlot (ctx : LedgerState.Context) (guardKey : RuntimeVal) :
    ctx.storage.slot .temporary guardKey = guardSlot ctx guardKey := rfl

/-- Whether an optional `.temporary` guard slot value represents an active lock.
Both `none` (absent) and `some (.bool false)` are unlocked; `some (.bool true)` (or any
non-false sentinel) is active. -/
def isGuardActive : Option RuntimeVal → Bool
  | none => false
  | some (.bool false) => false
  | some _ => true

@[simp] theorem isGuardActive_none : isGuardActive none = false := rfl
@[simp] theorem isGuardActive_false : isGuardActive (some (.bool false)) = false := rfl
@[simp] theorem isGuardActive_true : isGuardActive (some (.bool true)) = true := rfl

/-- Read the `.temporary` guard slot under `ctx.storage` footprint enforcement. -/
def readGuardSlot (ctx : LedgerState.Context) (st : LedgerState.State)
    (guardKey : RuntimeVal) : Except HostError (Option RuntimeVal) := do
  let slot := ctx.storage.slot .temporary guardKey
  (SorobanLean.Host.Storage.enforce ctx.storage slot .readOnly).mapError HostError.ofStorageError
  return SorobanLean.Host.Storage.valueAt st.store slot

/-- Parameterized `.temporary`-storage reentrancy guard:
1. Checks `(ctx.contractId, .temporary, guardKey)` is absent or `.bool false` (fails if active),
2. Writes `.bool true` to `(ctx.contractId, .temporary, guardKey)`,
3. Runs `body`, and
4. Removes `(ctx.contractId, .temporary, guardKey)` upon completion. -/
def withReentrancyGuard {α : Type} (guardKey : RuntimeVal) (ctx : LedgerState.Context)
    (st : LedgerState.State)
    (body : LedgerState.State → Except HostError (α × LedgerState.State)) :
    Except HostError (α × LedgerState.State) := do
  let cur ← readGuardSlot ctx st guardKey
  if isGuardActive cur then
    throw reentrancyLockedError
  let lockedStore ← (SorobanLean.Host.Storage.putContractData ctx.storage st.store .temporary
    guardKey (.bool true)).mapError HostError.ofStorageError
  let out ← body { st with store := lockedStore }
  let res := out.1
  let afterSt := out.2
  let unlockedStore ← (SorobanLean.Host.Storage.delContractData ctx.storage afterSt.store .temporary
    guardKey).mapError HostError.ofStorageError
  return (res, { afterSt with store := unlockedStore })

/-- Any nested or reentrant call to `withReentrancyGuard` with the same `(ctx.contractId, guardKey)`
while the lock slot is active (`some (.bool true)`) fails immediately without running `body`. -/
theorem withReentrancyGuard_reentry_blocked {α : Type}
    (guardKey : RuntimeVal) (ctx : LedgerState.Context) (st : LedgerState.State)
    (body : LedgerState.State → Except HostError (α × LedgerState.State))
    (hLocked : SorobanLean.Host.Storage.valueAt st.store ⟨ctx.contractId, .temporary, guardKey⟩ =
      some (.bool true)) :
    (∃ err, withReentrancyGuard guardKey ctx st body = .error err) ∧
    (SorobanLean.Host.Storage.enforce ctx.storage ⟨ctx.contractId, .temporary, guardKey⟩ .readOnly = .ok () →
      withReentrancyGuard guardKey ctx st body = .error reentrancyLockedError) := by
  have hSlot : ctx.storage.slot .temporary guardKey = ⟨ctx.contractId, .temporary, guardKey⟩ := rfl
  constructor
  · unfold withReentrancyGuard readGuardSlot
    rw [hSlot]
    cases hEnf : SorobanLean.Host.Storage.enforce ctx.storage ⟨ctx.contractId, .temporary, guardKey⟩ .readOnly with
    | error e =>
      exact ⟨HostError.ofStorageError e, by soroban_rollback [hEnf]⟩
    | ok u =>
      cases u
      exact ⟨reentrancyLockedError, by soroban_rollback [hEnf, hLocked]⟩
  · intro hEnf
    soroban_rollback [withReentrancyGuard, readGuardSlot, hSlot, hEnf, hLocked]

/-- Inside `withReentrancyGuard`, the state `lockedSt` passed into `body` has `.bool true` at
`(ctx.contractId, .temporary, guardKey)`, so any nested reentrant invocation sharing that slot
and contract ID is immediately rejected. -/
theorem withReentrancyGuard_nested_call_blocked {α : Type}
    (guardKey : RuntimeVal) (ctx reentrantCtx : LedgerState.Context)
    (st reentrantSt : LedgerState.State) (lockedStore : LedgerState.Store)
    (innerBody : LedgerState.State → Except HostError (α × LedgerState.State))
    (hPut : SorobanLean.Host.Storage.putContractData ctx.storage st.store .temporary
      guardKey (.bool true) = .ok lockedStore)
    (hSameContract : reentrantCtx.contractId = ctx.contractId)
    (hPreservedLock : reentrantSt.store ⟨ctx.contractId, .temporary, guardKey⟩ =
      lockedStore ⟨ctx.contractId, .temporary, guardKey⟩) :
    ∃ err, withReentrancyGuard guardKey reentrantCtx reentrantSt innerBody = .error err := by
  have hEff := (SorobanLean.Host.Storage.put_contract_data_effect
    ctx.storage st.store lockedStore .temporary guardKey (.bool true) hPut).1
  have hLocked : SorobanLean.Host.Storage.valueAt reentrantSt.store
      ⟨reentrantCtx.contractId, .temporary, guardKey⟩ = some (.bool true) := by
    rw [hSameContract]
    simp only [SorobanLean.Host.Storage.valueAt, hPreservedLock]
    exact hEff
  exact (withReentrancyGuard_reentry_blocked guardKey reentrantCtx reentrantSt innerBody hLocked).1

/-- When `withReentrancyGuard` succeeds, it removes `(ctx.contractId, .temporary, guardKey)`,
leaving the lock slot equal to `none` so sequential non-reentrant calls succeed. -/
theorem withReentrancyGuard_clears_lock_on_ok {α : Type}
    {guardKey : RuntimeVal} {ctx : LedgerState.Context} {st finalSt : LedgerState.State}
    {body : LedgerState.State → Except HostError (α × LedgerState.State)} {res : α}
    (hOk : withReentrancyGuard guardKey ctx st body = .ok (res, finalSt)) :
    finalSt.store ⟨ctx.contractId, .temporary, guardKey⟩ = none := by
  unfold withReentrancyGuard at hOk
  aeneas_unwrap at hOk
  rename_i unlockedStore hDel _ hStEq
  have hDelOk := SacContractBalance.mapError_eq_ok hDel
  have hCleared := (SorobanLean.Host.Storage.del_contract_data_effect
    ctx.storage _ unlockedStore .temporary guardKey hDelOk).1
  subst hStEq
  exact hCleared

/-- Sequential non-reentrant composition: once a first `withReentrancyGuard` call completes,
the cleared lock allows a second `withReentrancyGuard` call on the resulting state to succeed. -/
theorem withReentrancyGuard_sequential_ok {α β : Type}
    {guardKey : RuntimeVal} {ctx : LedgerState.Context}
    {st0 st1 after2 : LedgerState.State}
    {body1 : LedgerState.State → Except HostError (α × LedgerState.State)}
    {body2 : LedgerState.State → Except HostError (β × LedgerState.State)}
    {v1 : α} {v2 : β}
    (hPerm : ctx.storage.footprint ⟨ctx.contractId, .temporary, guardKey⟩ = some .readWrite)
    (hFirst : withReentrancyGuard guardKey ctx st0 body1 = .ok (v1, st1))
    (hSecondBody : body2 { st1 with store := (SorobanLean.Host.Storage.updateSlot st1.store
        (guardSlot ctx guardKey)
        (some ⟨.bool true, some ctx.storage.temporaryMinLiveUntil⟩)) } = .ok (v2, after2)) :
    withReentrancyGuard guardKey ctx st1 body2 =
      .ok (v2, { after2 with store := (SorobanLean.Host.Storage.updateSlot after2.store
        (guardSlot ctx guardKey) none) }) := by
  have hCleared := withReentrancyGuard_clears_lock_on_ok hFirst
  have hSlot : ctx.storage.slot .temporary guardKey = guardSlot ctx guardKey := rfl
  have hEnfW : SorobanLean.Host.Storage.enforce ctx.storage
      (guardSlot ctx guardKey) .readWrite = .ok () := by
    simp [guardSlot, SorobanLean.Host.Storage.enforce, SorobanLean.Host.Storage.Access.permits, hPerm]
  have hEnfR : SorobanLean.Host.Storage.enforce ctx.storage
      (guardSlot ctx guardKey) .readOnly = .ok () :=
    SorobanLean.Host.Storage.enforce_read_of_write ctx.storage _ hEnfW
  have hValNone : SorobanLean.Host.Storage.valueAt st1.store
      (guardSlot ctx guardKey) = none := by
    simp [guardSlot, SorobanLean.Host.Storage.valueAt, hCleared]
  have hPut : SorobanLean.Host.Storage.putContractData ctx.storage st1.store .temporary
      guardKey (.bool true) =
      .ok (SorobanLean.Host.Storage.updateSlot st1.store (guardSlot ctx guardKey)
        (some ⟨.bool true, some ctx.storage.temporaryMinLiveUntil⟩)) := by
    have hCleared' : st1.store (guardSlot ctx guardKey) = none := hCleared
    simp [SorobanLean.Host.Storage.putContractData, hSlot, hEnfW, hCleared',
      SorobanLean.Host.Storage.Context.ttlForNewEntry, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hDel : SorobanLean.Host.Storage.delContractData ctx.storage after2.store .temporary guardKey =
      .ok (SorobanLean.Host.Storage.updateSlot after2.store
        (guardSlot ctx guardKey) none) := by
    simp [SorobanLean.Host.Storage.delContractData, hSlot, hEnfW, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  simp [withReentrancyGuard, readGuardSlot, hSlot, hEnfR, hValNone, hPut, hSecondBody, hDel,
    Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure]

/-- Frame preservation for `.persistent` and `.instance` storage: if `body` preserves a
non-temporary slot, the `withReentrancyGuard` envelope preserves it as well. -/
theorem withReentrancyGuard_preserves_persistent_and_instance {α : Type}
    {guardKey : RuntimeVal} {ctx : LedgerState.Context} {st finalSt : LedgerState.State}
    {body : LedgerState.State → Except HostError (α × LedgerState.State)} {res : α}
    (slot : SorobanLean.Host.Storage.Slot Auth.ContractId RuntimeVal)
    (hNonTemp : slot.durability ≠ .temporary)
    (hBodyFrame : ∀ sIn v sOut, body sIn = .ok (v, sOut) → sOut.store slot = sIn.store slot)
    (hOk : withReentrancyGuard guardKey ctx st body = .ok (res, finalSt)) :
    finalSt.store slot = st.store slot := by
  unfold withReentrancyGuard at hOk
  aeneas_unwrap at hOk
  rename_i lockedStore hPut out hBody unlockedStore hDel _ hStEq
  have hPutOk := SacContractBalance.mapError_eq_ok hPut
  have hDelOk := SacContractBalance.mapError_eq_ok hDel
  have hNeSlot : slot ≠ ctx.storage.slot .temporary guardKey := by
    soroban_frame
  have hStep1 : lockedStore slot = st.store slot :=
    (SorobanLean.Host.Storage.put_contract_data_effect _ _ _ _ _ _ hPutOk).2.2 slot hNeSlot
  have hStep2 : out.2.store slot = lockedStore slot :=
    hBodyFrame { st with store := lockedStore } out.1 out.2 (by rcases out; exact hBody)
  have hStep3 : unlockedStore slot = out.2.store slot :=
    (SorobanLean.Host.Storage.del_contract_data_effect _ _ _ _ _ hDelOk).2 slot hNeSlot
  subst hStEq
  dsimp only
  rw [hStep3, hStep2, hStep1]

/-! ### Concrete Non-Vacuity Witness for `ReentrancyGuard` -/

private def wGuardCid : Auth.ContractId := 42#256
private def wGuardKey : RuntimeVal := .symbol "ReentrancyLock".toUTF8

private def wGuardCtx : LedgerState.Context :=
  { storage := { currentContract := wGuardCid, footprint := fun _ => some .readWrite,
                 temporaryMinLiveUntil := 500, persistentMinLiveUntil := 1000 },
    time := { sequence := 10, maxLiveUntil := 6311999 },
    source := 0#256,
    ttlContext := { currentContract := (), footprint := fun _ => some .readWrite,
                    temporaryMinLiveUntil := 500, persistentMinLiveUntil := 1000 } }

private def wGuardSt0 : LedgerState.State :=
  { store := fun _ => none,
    auth := { source := 0#256, frames := [], trackers := [], invokerTrackers := [] },
    contractTtl := fun _ => none,
    events := #[] }

/-- Concrete non-vacuity witness for `withReentrancyGuard`:
1. Legitimate non-reentrant call succeeds (`.ok (7, st1)`) and clears the lock slot to `none`,
2. Sequential non-reentrant call from `st1` succeeds (`.ok (14, st2)`), and
3. Reentrant nested call from inside `body` is blocked with `.error reentrancyLockedError` and
   rolls back atomically to `wGuardSt0`. -/
theorem withReentrancyGuard_nonvacuous :
    (∃ st1 st2,
      withReentrancyGuard wGuardKey wGuardCtx wGuardSt0 (fun s => .ok (7, s)) = .ok (7, st1) ∧
      st1.store ⟨wGuardCtx.contractId, .temporary, wGuardKey⟩ = none ∧
      withReentrancyGuard wGuardKey wGuardCtx st1 (fun s => .ok (14, s)) = .ok (14, st2) ∧
      st2.store ⟨wGuardCtx.contractId, .temporary, wGuardKey⟩ = none) ∧
    LedgerState.runAtomic
      (fun s (_ : Unit) =>
        withReentrancyGuard wGuardKey wGuardCtx s fun lockedSt =>
          withReentrancyGuard wGuardKey wGuardCtx lockedSt (fun sInner => .ok (99, sInner)))
      wGuardSt0 () = (.error reentrancyLockedError, wGuardSt0) := by
  constructor
  · let slot0 := guardSlot wGuardCtx wGuardKey
    let locked0 := SorobanLean.Host.Storage.updateSlot wGuardSt0.store slot0
      (some ⟨.bool true, some wGuardCtx.storage.temporaryMinLiveUntil⟩)
    let unlocked0 := SorobanLean.Host.Storage.updateSlot locked0 slot0 none
    let st1 : LedgerState.State := { wGuardSt0 with store := unlocked0 }
    have hOk1 : withReentrancyGuard wGuardKey wGuardCtx wGuardSt0 (fun s => .ok (7, s)) = .ok (7, st1) := rfl
    have hClr1 := withReentrancyGuard_clears_lock_on_ok hOk1
    have hOk2 := withReentrancyGuard_sequential_ok
      (body2 := fun s => .ok (14, s)) (v2 := 14)
      (by rfl) hOk1 rfl
    exact ⟨st1, _, hOk1, hClr1, hOk2, withReentrancyGuard_clears_lock_on_ok hOk2⟩
  · soroban_rollback [withReentrancyGuard, readGuardSlot, wGuardCtx, wGuardSt0,
      SorobanLean.Host.Storage.enforce, SorobanLean.Host.Storage.Access.permits,
      SorobanLean.Host.Storage.putContractData, SorobanLean.Host.Storage.valueAt,
      SorobanLean.Host.Storage.updateSlot]

end ReentrancyGuard

export ReentrancyGuard (
  reentrancyLockedError
  guardSlot
  isGuardActive
  readGuardSlot
  withReentrancyGuard
  withReentrancyGuard_reentry_blocked
  withReentrancyGuard_nested_call_blocked
  withReentrancyGuard_clears_lock_on_ok
  withReentrancyGuard_sequential_ok
  withReentrancyGuard_preserves_persistent_and_instance
  withReentrancyGuard_nonvacuous
)

/-! ## 2. `BalanceDelta` -/

namespace BalanceDelta

/-- Contract error raised when `balAfter < balBefore` (unexpected net outflow from `vaultAddr`). -/
def balanceDeltaUnderflowError : HostError := .contractError 2

/-- Contract error raised when `refundAmount` produces a negative refund or exceeds `balAfter - balBefore`. -/
def balanceDeltaRefundError : HostError := .contractError 3

/-- Read `account`'s SAC balance on token `tok` (matching `HostBridge.tokenBalance` on
`CrossContract.withContractEnv { ctx, state := st } tok`). -/
def readSacContractBalance (ctx : LedgerState.Context) (tok : Auth.ContractId)
    (st : LedgerState.State) (account : Auth.ContractId) :
    Except HostError (Int × LedgerState.State) :=
  StellarAsset.balance (CrossContract.withContractCtx ctx tok) st (.contract account)

/-- Exact correspondence between `readSacContractBalance` and `HostBridge.tokenBalance`. -/
theorem readSacContractBalance_eq_tokenBalance (ctx : LedgerState.Context)
    (tok account : Auth.ContractId) (st : LedgerState.State) :
    let env := CrossContract.withContractEnv { ctx := ctx, state := st } tok
    HostBridge.liftHost ((readSacContractBalance ctx tok st account).map fun (val, nextSt) =>
      (val, { env with state := nextSt })) =
    HostBridge.tokenBalance env (.contract account) := rfl

/-- `readSacContractBalance` returns `sacBalOf tok st.store account` and preserves every
contract's `sacBalOf` (and `sumBalances`) on `tok`. -/
theorem readSacContractBalance_spec {ctx : LedgerState.Context} {tok account : Auth.ContractId}
    {st nextSt : LedgerState.State} {bal : Int}
    (hRead : readSacContractBalance ctx tok st account = .ok (bal, nextSt)) :
    bal = SacConservation.sacBalOf tok st.store account ∧
    (∀ owner, SacConservation.sacBalOf tok nextSt.store owner =
      SacConservation.sacBalOf tok st.store owner) ∧
    (∀ parties, SacConservation.sumBalances tok nextSt.store parties =
      SacConservation.sumBalances tok st.store parties) := by
  unfold readSacContractBalance at hRead
  set tokCtx := CrossContract.withContractCtx ctx tok
  obtain ⟨live, hExt, hRaw, _⟩ := StellarAsset.balance_extends_ttl hRead
  have hLiveStore : live.store = st.store := (StellarAsset.extend_preserves_fields hExt).1
  unfold StellarAsset.rawBalance at hRaw
  obtain ⟨⟨val, st1⟩, hCb, hMapEq⟩ := SacContractBalance.map_eq_ok hRaw
  obtain ⟨hValEq, hNextEq⟩ := Prod.mk.inj hMapEq
  subst hValEq
  have hNextStore : nextSt.store = st1 := by rw [← hNextEq]
  have hSlotEq : ∀ owner,
      tokCtx.storage.slot .persistent (SacContractBalance.key owner) =
        ⟨tok, .persistent, SacContractBalance.key owner⟩ := fun _ => rfl
  unfold SacContractBalance.balance at hCb
  obtain ⟨rawOpt, hReadRaw, hCb⟩ := SacContractBalance.successfulBind hCb
  have hRawAt : SorobanLean.Host.Storage.valueAt live.store
      ⟨tok, .persistent, SacContractBalance.key account⟩ = rawOpt := by
    unfold SacContractBalance.readRaw SacContractBalance.readLedgerSlot at hReadRaw
    obtain ⟨_, _, hPure⟩ := SacContractBalance.successfulBind hReadRaw
    simp only [Pure.pure, Except.pure, Except.ok.injEq, hSlotEq] at hPure
    exact hPure
  rw [hLiveStore] at hRawAt
  cases rawOpt with
  | none =>
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hCb
    obtain ⟨hZ, hSt1⟩ := hCb
    subst hZ; subst hSt1
    have hBal0 : SacConservation.sacBalOf tok st.store account = 0 := by
      simp [SacConservation.sacBalOf, hRawAt]
    refine ⟨hBal0.symm, fun owner => ?_, fun parties => ?_⟩
    · simp [hNextStore, hLiveStore]
    · exact SacConservation.sumBalances_congr fun p _ => by simp [hNextStore, hLiveStore]
  | some raw =>
    obtain ⟨extStore, hExtBal, hCb⟩ := SacContractBalance.successfulBind hCb
    obtain ⟨decoded, hDec, hDone⟩ := SacContractBalance.successfulBind hCb
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hDone
    obtain ⟨hV, hSt1⟩ := hDone
    subst hV; subst hSt1
    have hBalDec : SacConservation.sacBalOf tok st.store account = decoded.amount := by
      simp [SacConservation.sacBalOf, hRawAt, hDec]
    have hPresOwner : ∀ owner,
        SacConservation.sacBalOf tok nextSt.store owner =
          SacConservation.sacBalOf tok st.store owner := by
      intro owner
      have hValPres := SorobanLean.Host.Storage.extend_contract_data_ttl_preserves_value
        tokCtx.storage live.store extStore tokCtx.time .persistent (SacContractBalance.key account)
        SacContractBalance.balanceThreshold SacContractBalance.balanceExtension
        (SacContractBalance.mapError_eq_ok hExtBal)
        ⟨tok, .persistent, SacContractBalance.key owner⟩
      simp only [SacConservation.sacBalOf, hNextStore, hValPres, hLiveStore]
    exact ⟨hBalDec.symm, hPresOwner,
      fun parties => SacConservation.sumBalances_congr fun p _ => hPresOwner p⟩

/-- Parameterized SAC balance-delta execution envelope:
1. Reads `balBefore` of `vaultAddr` on SAC token `tok`,
2. Runs `body`,
3. Reads `balAfter` of `vaultAddr` on `tok`,
4. Requires `0 ≤ balAfter - balBefore`,
5. Computes `refund := refundAmount (balAfter - balBefore)`, requiring `0 ≤ refund ≤ balAfter - balBefore`,
6. When `0 < refund`, transfers `refund` from `vaultAddr` to `refundTo` via `nestedSacTransfer`. -/
def withBalanceDelta {α : Type}
    (tok : Auth.ContractId) (vaultAddr : Auth.ContractId) (refundTo : Auth.ContractId)
    (ctx : LedgerState.Context) (st : LedgerState.State)
    (body : LedgerState.State → Except HostError (α × LedgerState.State))
    (refundAmount : Int → Int) : Except HostError (α × LedgerState.State) := do
  let b1 ← readSacContractBalance ctx tok st vaultAddr
  let balBefore := b1.1
  let st1 := b1.2
  let b2 ← body st1
  let res := b2.1
  let st2 := b2.2
  let b3 ← readSacContractBalance ctx tok st2 vaultAddr
  let balAfter := b3.1
  let st3 := b3.2
  let delta := balAfter - balBefore
  if delta < 0 then
    throw balanceDeltaUnderflowError
  let refund := refundAmount delta
  if refund < 0 then
    throw balanceDeltaRefundError
  if delta < refund then
    throw balanceDeltaRefundError
  if 0 < refund then
    match (CrossContract.nestedSacTransfer ctx tok (.contract vaultAddr) (.contract refundTo) refund).run st3 with
    | (.ok (), st4) => return (res, st4)
    | (.error err, _) => throw err
  else
    return (res, st3)

/-- Unconditional pre-existing reserve protection (zero assumptions on `body`):
even for an arbitrary untrusted `body`, if `withBalanceDelta` succeeds, `vaultAddr`'s final SAC
balance on `tok` is at least its pre-existing balance `balBefore`. -/
theorem balanceDelta_reserves_unconditional {α : Type}
    {tok vaultAddr refundTo : Auth.ContractId}
    {ctx : LedgerState.Context} {st stFinal : LedgerState.State}
    {body : LedgerState.State → Except HostError (α × LedgerState.State)}
    {refundAmount : Int → Int} {res : α}
    (hOk : withBalanceDelta tok vaultAddr refundTo ctx st body refundAmount = .ok (res, stFinal)) :
    SacConservation.sacBalOf tok stFinal.store vaultAddr ≥
      SacConservation.sacBalOf tok st.store vaultAddr := by
  unfold withBalanceDelta at hOk
  aeneas_unwrap at hOk
  rename_i pair1 hRead1 pair2 _ pair3 hRead2 hDeltaNonneg hRefNonneg hRefLe
  rcases pair1 with ⟨balBefore, st1⟩
  rcases pair2 with ⟨bodyRes, st2⟩
  rcases pair3 with ⟨balAfter, st3⟩
  dsimp only at hRead1 hRead2 hDeltaNonneg hRefNonneg hRefLe hOk
  obtain ⟨hBeforeEq, _, _⟩ := readSacContractBalance_spec hRead1
  obtain ⟨hAfterEq, hPres3, _⟩ := readSacContractBalance_spec hRead2
  have hAfter3 : SacConservation.sacBalOf tok st3.store vaultAddr = balAfter := by
    rw [hPres3 vaultAddr, ← hAfterEq]
  by_cases hPos : 0 < refundAmount (balAfter - balBefore)
  · simp only [hPos, ↓reduceIte] at hOk
    cases hTr : (CrossContract.nestedSacTransfer ctx tok (.contract vaultAddr)
        (.contract refundTo) (refundAmount (balAfter - balBefore))).run st3 with
    | mk trRes st4 =>
      rw [hTr] at hOk
      cases trRes with
      | error err => soroban_rollback at hOk
      | ok u =>
        cases u
        dsimp only at hOk
        aeneas_unwrap at hOk
        obtain ⟨_, hSame, hDiff⟩ := CrossContract.nestedSacTransfer_balance_effect hTr
        subst stFinal
        by_cases hEq : vaultAddr = refundTo
        · have hS := hSame hEq vaultAddr
          omega
        · have hD := (hDiff hEq).1
          omega
  · simp only [hPos, ↓reduceIte] at hOk
    aeneas_unwrap at hOk
    subst stFinal
    omega

/-- **Flagship Reserve Protection & Total SAC Conservation (`balanceDelta_protects_preExisting_reserves`):**
No matter what `balBefore` pre-existed in `vaultAddr` (fees, user deposits, protocol reserves),
whenever `withBalanceDelta` succeeds and `body` conserves SAC balances across `parties`:
1. `sacBalOf tok stFinal.store vaultAddr ≥ sacBalOf tok st.store vaultAddr` (`vaultBalance_final ≥ balBefore`), AND
2. `sumBalances tok stFinal.store parties = sumBalances tok st.store parties` (total SAC balances conserved). -/
theorem balanceDelta_protects_preExisting_reserves {α : Type}
    {tok vaultAddr refundTo : Auth.ContractId}
    {ctx : LedgerState.Context} {st stFinal : LedgerState.State}
    {body : LedgerState.State → Except HostError (α × LedgerState.State)}
    {refundAmount : Int → Int} {res : α}
    {parties : List Auth.ContractId}
    (hNodup : parties.Nodup)
    (hVaultIn : vaultAddr ∈ parties)
    (hRefundIn : refundTo ∈ parties)
    (hBodyConserves : ∀ sIn v sOut, body sIn = .ok (v, sOut) →
      SacConservation.sumBalances tok sOut.store parties =
        SacConservation.sumBalances tok sIn.store parties)
    (hOk : withBalanceDelta tok vaultAddr refundTo ctx st body refundAmount = .ok (res, stFinal)) :
    SacConservation.sacBalOf tok stFinal.store vaultAddr ≥
      SacConservation.sacBalOf tok st.store vaultAddr ∧
    SacConservation.sumBalances tok stFinal.store parties =
      SacConservation.sumBalances tok st.store parties := by
  refine ⟨balanceDelta_reserves_unconditional hOk, ?_⟩
  unfold withBalanceDelta at hOk
  aeneas_unwrap at hOk
  rename_i pair1 hRead1 pair2 hBody pair3 hRead2 _ _ _
  rcases pair1 with ⟨balBefore, st1⟩
  rcases pair2 with ⟨bodyRes, st2⟩
  rcases pair3 with ⟨balAfter, st3⟩
  dsimp only at hRead1 hBody hRead2 hOk
  have hSum1 := (readSacContractBalance_spec hRead1).2.2 parties
  have hSum2 := hBodyConserves st1 bodyRes st2 hBody
  have hSum3 := (readSacContractBalance_spec hRead2).2.2 parties
  by_cases hPos : 0 < refundAmount (balAfter - balBefore)
  · simp only [hPos, ↓reduceIte] at hOk
    cases hTr : (CrossContract.nestedSacTransfer ctx tok (.contract vaultAddr)
        (.contract refundTo) (refundAmount (balAfter - balBefore))).run st3 with
    | mk trRes st4 =>
      rw [hTr] at hOk
      cases trRes with
      | error err => soroban_rollback at hOk
      | ok u =>
        cases u
        dsimp only at hOk
        aeneas_unwrap at hOk
        have hSum4 := CrossContract.nestedSacTransfer_conserves_sum hNodup hVaultIn hRefundIn hTr
        subst stFinal
        rw [hSum4, hSum3, hSum2, hSum1]
  · simp only [hPos, ↓reduceIte] at hOk
    aeneas_unwrap at hOk
    subst stFinal
    rw [hSum3, hSum2, hSum1]

/-! ### Concrete Non-Vacuity Witness for `BalanceDelta` -/

private def wDeltaTok : Auth.ContractId := 90#256
private def wDeltaVault : Auth.ContractId := 10#256
private def wDeltaUser : Auth.ContractId := 20#256
private def wDeltaRefundTo : Auth.ContractId := 30#256
private def wDeltaParties : List Auth.ContractId := [wDeltaUser, wDeltaVault, wDeltaRefundTo]

private def wDeltaBals0 : Auth.ContractId → Int :=
  fun p => if p = wDeltaUser then 2000 else if p = wDeltaVault then 500 else 100

private def wDeltaStorageCtx : LedgerState.StorageContext :=
  { currentContract := wDeltaVault, footprint := fun _ => some .readWrite,
    temporaryMinLiveUntil := 0, persistentMinLiveUntil := 0 }

private def wDeltaTtlCtx : ContractTtl.Context :=
  { currentContract := (), footprint := fun _ => some .readWrite,
    temporaryMinLiveUntil := 0, persistentMinLiveUntil := 0 }

private def wDeltaCtx : LedgerState.Context :=
  { storage := wDeltaStorageCtx,
    time := { sequence := 10, maxLiveUntil := 6311999 },
    source := 0#256,
    ttlContext := wDeltaTtlCtx }

private def wDeltaTtl : ContractTtl.State := fun slot =>
  if slot = ContractTtl.slot (.instance wDeltaTok) then
    some ⟨.instance .stellarAsset, some 1000000⟩
  else none

private def wDeltaStore0 : LedgerState.Store := fun slot =>
  if slot = ⟨wDeltaTok, .instance, SacMetadata.assetKey⟩ then
    some ⟨SacMetadata.encodeAsset .native, none⟩
  else if slot = ⟨wDeltaTok, .instance, SacMetadata.metadataKey⟩ then
    some ⟨SacMetadata.encodeText (SacMetadata.text .native), none⟩
  else if slot = ⟨wDeltaTok, .persistent, SacContractBalance.key wDeltaUser⟩ then
    some ⟨SacContractBalance.encode ⟨2000, true, false⟩, some 1000000⟩
  else if slot = ⟨wDeltaTok, .persistent, SacContractBalance.key wDeltaVault⟩ then
    some ⟨SacContractBalance.encode ⟨500, true, false⟩, some 1000000⟩
  else if slot = ⟨wDeltaTok, .persistent, SacContractBalance.key wDeltaRefundTo⟩ then
    some ⟨SacContractBalance.encode ⟨100, true, false⟩, some 1000000⟩
  else none

private def wDeltaSt0 : LedgerState.State :=
  { store := wDeltaStore0,
    auth := { source := 0#256,
              frames := [⟨wDeltaVault, "executeWithRefund", []⟩],
              trackers := [],
              invokerTrackers := [] },
    contractTtl := wDeltaTtl,
    events := #[] }

private theorem wDeltaTokCtx_permissive :
    ConcreteWitness.PermissiveCtx (CrossContract.withContractCtx wDeltaCtx wDeltaTok) wDeltaTok 1000000 := by
  soroban_witness [wDeltaCtx, wDeltaStorageCtx, wDeltaTtlCtx, wDeltaTok]

private theorem wDeltaSt0_wf :
    ConcreteWitness.WellFormedSacToken wDeltaTok wDeltaParties 1000000 wDeltaSt0 wDeltaBals0 := by
  refine
    { noSigned := rfl
      ttlLive := by simp [wDeltaSt0, wDeltaTtl]
      noRef := fun cid ref => by
        have h1 : (⟨cid, .persistent, .executableTag ref⟩ : Storage.Slot Auth.ContractId RuntimeVal) ≠
            ⟨wDeltaTok, .instance, SacMetadata.assetKey⟩ := by soroban_frame
        have h2 : (⟨cid, .persistent, .executableTag ref⟩ : Storage.Slot Auth.ContractId RuntimeVal) ≠
            ⟨wDeltaTok, .instance, SacMetadata.metadataKey⟩ := by soroban_frame
        have h3 : (⟨cid, .persistent, .executableTag ref⟩ : Storage.Slot Auth.ContractId RuntimeVal) ≠
            ⟨wDeltaTok, .persistent, SacContractBalance.key wDeltaUser⟩ := by soroban_frame
        have h4 : (⟨cid, .persistent, .executableTag ref⟩ : Storage.Slot Auth.ContractId RuntimeVal) ≠
            ⟨wDeltaTok, .persistent, SacContractBalance.key wDeltaVault⟩ := by soroban_frame
        have h5 : (⟨cid, .persistent, .executableTag ref⟩ : Storage.Slot Auth.ContractId RuntimeVal) ≠
            ⟨wDeltaTok, .persistent, SacContractBalance.key wDeltaRefundTo⟩ := by soroban_frame
        simp [wDeltaSt0, wDeltaStore0, h1, h2, h3, h4, h5]
      noRefTtl := fun ref => by
        have hNe : ContractTtl.slot (.reference ref) ≠ ContractTtl.slot (.instance wDeltaTok) := by
          soroban_frame
        simp [wDeltaSt0, wDeltaTtl, hNe]
      hasAsset := by simp [wDeltaSt0, wDeltaStore0]
      hasMeta := by
        have hNe : (⟨wDeltaTok, .instance, SacMetadata.metadataKey⟩ : Storage.Slot Auth.ContractId RuntimeVal) ≠
            ⟨wDeltaTok, .instance, SacMetadata.assetKey⟩ := by soroban_frame
        simp [wDeltaSt0, wDeltaStore0, hNe]
      hasBal := fun owner hMem => by
        simp only [wDeltaParties, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl
        · refine ⟨?_, by soroban_witness [wDeltaBals0, wDeltaUser]⟩
          have h1 : (⟨wDeltaTok, .persistent, SacContractBalance.key wDeltaUser⟩ :
              Storage.Slot Auth.ContractId RuntimeVal) ≠ ⟨wDeltaTok, .instance, SacMetadata.assetKey⟩ := by
            soroban_frame
          have h2 : (⟨wDeltaTok, .persistent, SacContractBalance.key wDeltaUser⟩ :
              Storage.Slot Auth.ContractId RuntimeVal) ≠ ⟨wDeltaTok, .instance, SacMetadata.metadataKey⟩ := by
            soroban_frame
          have hBalEq : wDeltaBals0 wDeltaUser = 2000 := by decide
          simp [wDeltaSt0, wDeltaStore0, h1, h2, hBalEq]
        · refine ⟨?_, by soroban_witness [wDeltaBals0, wDeltaVault, wDeltaUser]⟩
          have h1 : (⟨wDeltaTok, .persistent, SacContractBalance.key wDeltaVault⟩ :
              Storage.Slot Auth.ContractId RuntimeVal) ≠ ⟨wDeltaTok, .instance, SacMetadata.assetKey⟩ := by
            soroban_frame
          have h2 : (⟨wDeltaTok, .persistent, SacContractBalance.key wDeltaVault⟩ :
              Storage.Slot Auth.ContractId RuntimeVal) ≠ ⟨wDeltaTok, .instance, SacMetadata.metadataKey⟩ := by
            soroban_frame
          have h3 : (⟨wDeltaTok, .persistent, SacContractBalance.key wDeltaVault⟩ :
              Storage.Slot Auth.ContractId RuntimeVal) ≠
              ⟨wDeltaTok, .persistent, SacContractBalance.key wDeltaUser⟩ := by
            soroban_frame [wDeltaVault, wDeltaUser]
          have hBalEq : wDeltaBals0 wDeltaVault = 500 := by decide
          simp [wDeltaSt0, wDeltaStore0, h1, h2, h3, hBalEq]
        · refine ⟨?_, by soroban_witness [wDeltaBals0, wDeltaRefundTo, wDeltaVault, wDeltaUser]⟩
          have h1 : (⟨wDeltaTok, .persistent, SacContractBalance.key wDeltaRefundTo⟩ :
              Storage.Slot Auth.ContractId RuntimeVal) ≠ ⟨wDeltaTok, .instance, SacMetadata.assetKey⟩ := by
            soroban_frame
          have h2 : (⟨wDeltaTok, .persistent, SacContractBalance.key wDeltaRefundTo⟩ :
              Storage.Slot Auth.ContractId RuntimeVal) ≠ ⟨wDeltaTok, .instance, SacMetadata.metadataKey⟩ := by
            soroban_frame
          have h3 : (⟨wDeltaTok, .persistent, SacContractBalance.key wDeltaRefundTo⟩ :
              Storage.Slot Auth.ContractId RuntimeVal) ≠
              ⟨wDeltaTok, .persistent, SacContractBalance.key wDeltaUser⟩ := by
            soroban_frame [wDeltaRefundTo, wDeltaUser]
          have h4 : (⟨wDeltaTok, .persistent, SacContractBalance.key wDeltaRefundTo⟩ :
              Storage.Slot Auth.ContractId RuntimeVal) ≠
              ⟨wDeltaTok, .persistent, SacContractBalance.key wDeltaVault⟩ := by
            soroban_frame [wDeltaRefundTo, wDeltaVault]
          have hBalEq : wDeltaBals0 wDeltaRefundTo = 100 := by decide
          simp [wDeltaSt0, wDeltaStore0, h1, h2, h3, h4, hBalEq] }

/-- Concrete callback body: `wDeltaVault` invokes `wDeltaUser.payVault()`, which transfers `400`
SAC tokens into `wDeltaVault` (raising `wDeltaVault` from pre-existing `500` to `900`). -/
private def wDeltaBody (s : LedgerState.State) : Except HostError (Int × LedgerState.State) :=
  let (res, nextSt) := LedgerState.call .prohibited wDeltaUser "payVault" []
    (do
      CrossContract.nestedSacTransfer wDeltaCtx wDeltaTok (.contract wDeltaUser) (.contract wDeltaVault) 400
      pure .void)
    s
  match res with
  | .ok _ => .ok (400, nextSt)
  | .error e => .error e

/-- Concrete non-vacuity witness for `withBalanceDelta` and `balanceDelta_protects_preExisting_reserves`:
`wDeltaVault` starts with `500` pre-existing reserves, receives `400` via `wDeltaBody` (`delta = 400`),
refunds `150` to `wDeltaRefundTo`, ends with `750 ≥ 500` in `wDeltaVault`, and conserves total SAC
supply `2600` across `[wDeltaUser, wDeltaVault, wDeltaRefundTo]`. -/
theorem withBalanceDelta_nonvacuous :
    ∃ stFinal,
      withBalanceDelta wDeltaTok wDeltaVault wDeltaRefundTo wDeltaCtx wDeltaSt0
        wDeltaBody (fun d => d - 250) = .ok (400, stFinal) ∧
      SacConservation.sacBalOf wDeltaTok stFinal.store wDeltaVault = 750 ∧
      SacConservation.sacBalOf wDeltaTok stFinal.store wDeltaVault ≥
        SacConservation.sacBalOf wDeltaTok wDeltaSt0.store wDeltaVault ∧
      SacConservation.sumBalances wDeltaTok stFinal.store wDeltaParties =
        SacConservation.sumBalances wDeltaTok wDeltaSt0.store wDeltaParties := by
  let env0 := CrossContract.withContractEnv { ctx := wDeltaCtx, state := wDeltaSt0 } wDeltaTok
  have hBal0 := ConcreteWitness.tokenBalance_wellFormed (env := env0)
    wDeltaTokCtx_permissive wDeltaSt0_wf (owner := wDeltaVault)
    (by soroban_witness [wDeltaParties, wDeltaUser, wDeltaVault, wDeltaRefundTo])
  have hRead1 : readSacContractBalance wDeltaCtx wDeltaTok wDeltaSt0 wDeltaVault = .ok (500, wDeltaSt0) := by
    unfold HostBridge.tokenBalance at hBal0
    have hMap := HostBridge.liftHost_ok_iff.mp hBal0
    obtain ⟨⟨b, s1⟩, hb, hEq⟩ := SacContractBalance.map_eq_ok hMap
    have hB : b = 500 := by
      have := (Prod.mk.inj hEq).1
      simpa [wDeltaBals0, wDeltaVault, wDeltaUser] using this
    have hS : s1 = wDeltaSt0 := by
      have := congrArg EnvState.state (Prod.mk.inj hEq).2
      exact this
    subst hB; subst hS; exact hb
  -- Step through `wDeltaBody wDeltaSt0`: push `wDeltaUser` frame, transfer 400 `wDeltaUser -> wDeltaVault`, pop frame
  let pushedUser := LedgerState.pushAuthFrame ⟨wDeltaUser, "payVault", []⟩ wDeltaSt0
  have hWfPushed : ConcreteWitness.WellFormedSacToken wDeltaTok wDeltaParties 1000000 pushedUser wDeltaBals0 :=
    ⟨rfl, wDeltaSt0_wf.ttlLive, wDeltaSt0_wf.noRef, wDeltaSt0_wf.noRefTtl,
     wDeltaSt0_wf.hasAsset, wDeltaSt0_wf.hasMeta, wDeltaSt0_wf.hasBal⟩
  obtain ⟨childSt, hNested1, hWfChild, hAuthChild, _, hNoSChild, _⟩ :=
    ConcreteWitness.nestedSacTransfer_direct_ok wDeltaUser wDeltaVault 400
      wDeltaTokCtx_permissive hWfPushed
      (by decide) rfl rfl rfl rfl
      (by soroban_witness [wDeltaParties])
      (by soroban_witness [wDeltaParties])
      (by soroban_witness [wDeltaUser, wDeltaVault])
      (by soroban_witness)
      (by soroban_witness [wDeltaBals0, wDeltaUser])
      (by soroban_witness [wDeltaBals0, wDeltaUser])
      (by soroban_witness [wDeltaBals0, wDeltaVault, wDeltaUser])
  let st2 := LedgerState.popAuthFrame childSt
  have hCallUser : LedgerState.call .prohibited wDeltaUser "payVault" []
      (do
        CrossContract.nestedSacTransfer wDeltaCtx wDeltaTok (.contract wDeltaUser) (.contract wDeltaVault) 400
        pure RuntimeVal.void) wDeltaSt0 = (.ok .void, st2) := by
    apply ConcreteWitness.ledgerCall_ok (by decide)
    simp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, StateT.bind,
      Pure.pure, ExceptT.pure]
    have hN : CrossContract.nestedSacTransfer wDeltaCtx wDeltaTok (.contract wDeltaUser)
        (.contract wDeltaVault) 400 pushedUser = (.ok (), childSt) := hNested1
    rw [hN]; rfl
  have hBodyOk : wDeltaBody wDeltaSt0 = .ok (400, st2) := by
    unfold wDeltaBody; rw [hCallUser]
  -- `st2` satisfies `WellFormedSacToken` with `bals1 := updateBal wDeltaBals0 wDeltaUser wDeltaVault 400`
  let bals1 := ConcreteWitness.updateBal wDeltaBals0 wDeltaUser wDeltaVault 400
  have hSt2NoS : st2.signedAuthorization = none := by simp [st2, LedgerState.popAuthFrame, hNoSChild]
  have hWf2 : ConcreteWitness.WellFormedSacToken wDeltaTok wDeltaParties 1000000 st2 bals1 :=
    ⟨hSt2NoS, hWfChild.ttlLive, hWfChild.noRef, hWfChild.noRefTtl,
     hWfChild.hasAsset, hWfChild.hasMeta, hWfChild.hasBal⟩
  have hSt2Auth : st2.auth = wDeltaSt0.auth := by
    change childSt.auth.popFrame = wDeltaSt0.auth
    rw [hAuthChild]
    change (wDeltaSt0.auth.pushFrame _).popFrame = wDeltaSt0.auth
    rw [SourceAccountAuth.pop_pushed_frame_expires_pending_grants]
    exact ConcreteWitness.afterFailedChild_eq_self wDeltaSt0.auth rfl
  -- Second balance read on `st2` returns `900`
  let env2 := CrossContract.withContractEnv { ctx := wDeltaCtx, state := st2 } wDeltaTok
  have hBal2 := ConcreteWitness.tokenBalance_wellFormed (env := env2)
    wDeltaTokCtx_permissive hWf2 (owner := wDeltaVault)
    (by soroban_witness [wDeltaParties])
  have hRead2 : readSacContractBalance wDeltaCtx wDeltaTok st2 wDeltaVault = .ok (900, st2) := by
    unfold HostBridge.tokenBalance at hBal2
    have hMap := HostBridge.liftHost_ok_iff.mp hBal2
    obtain ⟨⟨b, s3⟩, hb, hEq⟩ := SacContractBalance.map_eq_ok hMap
    have hB : b = 900 := by
      have := (Prod.mk.inj hEq).1
      simpa [bals1, ConcreteWitness.updateBal, wDeltaBals0, wDeltaVault, wDeltaUser] using this
    have hS : s3 = st2 := congrArg EnvState.state (Prod.mk.inj hEq).2
    subst hB; subst hS; exact hb
  -- Refund transfer of `150` from `wDeltaVault` to `wDeltaRefundTo`
  obtain ⟨stFinal, hRefund, hWfFinal, _, _, _, _⟩ :=
    ConcreteWitness.nestedSacTransfer_direct_ok wDeltaVault wDeltaRefundTo 150
      wDeltaTokCtx_permissive hWf2
      (by rw [hSt2Auth]; decide)
      (by rw [hSt2Auth]; rfl)
      rfl rfl
      (by rw [hSt2Auth]; rfl)
      (by soroban_witness [wDeltaParties])
      (by soroban_witness [wDeltaParties])
      (by soroban_witness [wDeltaVault, wDeltaRefundTo])
      (by soroban_witness)
      (by soroban_witness [bals1, wDeltaBals0, wDeltaVault, wDeltaUser])
      (by soroban_witness [bals1, wDeltaBals0, wDeltaVault, wDeltaUser])
      (by soroban_witness [bals1, wDeltaBals0, wDeltaRefundTo, wDeltaVault, wDeltaUser])
  have hFull : withBalanceDelta wDeltaTok wDeltaVault wDeltaRefundTo wDeltaCtx wDeltaSt0
      wDeltaBody (fun d => d - 250) = .ok (400, stFinal) := by
    unfold withBalanceDelta
    rw [hRead1]
    simp only [Bind.bind, Except.bind]
    rw [hBodyOk]
    simp only
    rw [hRead2]
    have hArith1 : ¬ ((900 - 500 : Int) < 0) := by decide
    have hArith2 : ¬ ((150 : Int) < 0) := by decide
    have hArith3 : ¬ ((900 - 500 : Int) < 150) := by decide
    have hArith4 : (0 : Int) < 150 := by decide
    have hSubEq : (900 - 500 - 250 : Int) = 150 := by decide
    simp only [hSubEq, hArith1, hArith2, hArith3, hArith4, ↓reduceIte, Pure.pure, Except.pure]
    rw [hRefund]
  have hBodyCons : ∀ sIn v sOut, wDeltaBody sIn = .ok (v, sOut) →
      SacConservation.sumBalances wDeltaTok sOut.store wDeltaParties =
        SacConservation.sumBalances wDeltaTok sIn.store wDeltaParties := by
    intro sIn v sOut hB
    unfold wDeltaBody at hB
    cases hC : LedgerState.call .prohibited wDeltaUser "payVault" []
        (do
          CrossContract.nestedSacTransfer wDeltaCtx wDeltaTok (.contract wDeltaUser) (.contract wDeltaVault) 400
          pure RuntimeVal.void) sIn with
    | mk r nextS =>
      rw [hC] at hB
      cases r with
      | error e => cases hB
      | ok _ =>
        have hOutEq : nextS = sOut := (Prod.mk.inj (Except.ok.inj hB)).2
        subst hOutEq
        unfold LedgerState.call at hC
        cases hRe : LedgerState.checkReentry .prohibited sIn.activeFrames wDeltaUser with
        | error e => simp [hRe] at hC
        | ok u =>
          cases u
          simp only [hRe] at hC
          cases hRun : (do
              CrossContract.nestedSacTransfer wDeltaCtx wDeltaTok (.contract wDeltaUser) (.contract wDeltaVault) 400
              pure RuntimeVal.void).run (LedgerState.pushAuthFrame ⟨wDeltaUser, "payVault", []⟩ sIn) with
          | mk br chSt =>
            rw [hRun] at hC
            cases br with
            | error e => cases (Prod.mk.inj hC).1
            | ok _ =>
              have hPop : LedgerState.popAuthFrame chSt = nextS := (Prod.mk.inj hC).2
              subst hPop
              obtain ⟨⟨⟩, midS, hN, hP⟩ := CrossContract.exceptState_bind_ok hRun
              have hMidCh : midS = chSt := (Prod.mk.inj hP).2
              subst hMidCh
              have hSumN := CrossContract.nestedSacTransfer_conserves_sum
                (parties := wDeltaParties)
                (by soroban_witness [wDeltaParties, wDeltaUser, wDeltaVault, wDeltaRefundTo])
                (by soroban_witness [wDeltaParties])
                (by soroban_witness [wDeltaParties])
                hN
              exact hSumN
  obtain ⟨hResProt, hSumProt⟩ := balanceDelta_protects_preExisting_reserves
    (parties := wDeltaParties)
    (by soroban_witness [wDeltaParties, wDeltaUser, wDeltaVault, wDeltaRefundTo])
    (by soroban_witness [wDeltaParties])
    (by soroban_witness [wDeltaParties])
    hBodyCons hFull
  have hReadFinal := ConcreteWitness.sacBalanceRead_wellFormed wDeltaTokCtx_permissive hWfFinal
    (owner := wDeltaVault) (by soroban_witness [wDeltaParties])
  have hVault750 : SacConservation.sacBalOf wDeltaTok stFinal.store wDeltaVault = 750 := by
    have hEq := SacConservation.sacBalOf_eq_of_read hReadFinal
    simpa [CrossContract.withContractCtx, SacConservation.sacBalanceVal,
      ConcreteWitness.updateBal, bals1, wDeltaBals0, wDeltaVault, wDeltaRefundTo, wDeltaUser] using hEq
  exact ⟨stFinal, hFull, hVault750, hResProt, hSumProt⟩

end BalanceDelta

export BalanceDelta (
  balanceDeltaUnderflowError
  balanceDeltaRefundError
  readSacContractBalance
  readSacContractBalance_eq_tokenBalance
  readSacContractBalance_spec
  withBalanceDelta
  balanceDelta_reserves_unconditional
  balanceDelta_protects_preExisting_reserves
  withBalanceDelta_nonvacuous
)

/-! ## 3. `ProtocolMachine` -/

namespace ProtocolMachine

/-- Execute a single protocol operation `op` from state `s`. -/
def execStep {State Op Err : Type} (step : State → Op → Except Err State)
    (s : State) (op : Op) : Except Err State :=
  step s op

/-- Execute a finite sequence of protocol operations `trace : List Op` sequentially,
aborting on the first failing step. -/
def execTrace {State Op Err : Type} (step : State → Op → Except Err State) :
    State → List Op → Except Err State
  | s, [] => .ok s
  | s, op :: ops => do
    let s' ← execStep step s op
    execTrace step s' ops

@[simp] theorem execTrace_nil {State Op Err : Type}
    (step : State → Op → Except Err State) (s : State) :
    execTrace step s [] = .ok s := rfl

@[simp] theorem execTrace_cons {State Op Err : Type}
    (step : State → Op → Except Err State) (s : State) (op : Op) (ops : List Op) :
    execTrace step s (op :: ops) = (execStep step s op >>= fun s' => execTrace step s' ops) := rfl

theorem execTrace_append {State Op Err : Type}
    (step : State → Op → Except Err State) (s : State) (xs ys : List Op) :
    execTrace step s (xs ++ ys) = (execTrace step s xs >>= fun mid => execTrace step mid ys) := by
  induction xs generalizing s with
  | nil => simp [execTrace, Bind.bind, Except.bind]
  | cons x rest ih =>
    simp only [List.cons_append, execTrace]
    cases h : execStep step s x with
    | error e => simp [Bind.bind, Except.bind]
    | ok s' => simp [Bind.bind, Except.bind, ih s']

/-- Execute a batch of sub-operations atomically from `st0`: returns `(.ok (), stFinal)` when
every sub-operation succeeds, or rolls back atomically to `(.error err, st0)` if any
sub-operation fails (even after earlier sub-operations in the batch mutated intermediate states). -/
def execBatchAtomic {State Op Err : Type} (step : State → Op → Except Err State)
    (st0 : State) (ops : List Op) : Except Err Unit × State :=
  match execTrace step st0 ops with
  | .ok stFinal => (.ok (), stFinal)
  | .error err => (.error err, st0)

theorem execBatchAtomic_ok {State Op Err : Type}
    {step : State → Op → Except Err State} {st0 stFinal : State} {ops : List Op}
    (hOk : execTrace step st0 ops = .ok stFinal) :
    execBatchAtomic step st0 ops = (.ok (), stFinal) := by
  simp [execBatchAtomic, hOk]

theorem execBatchAtomic_error_rolls_back {State Op Err : Type}
    {step : State → Op → Except Err State} {st0 : State} {ops : List Op} {err : Err}
    (hErr : execTrace step st0 ops = .error err) :
    execBatchAtomic step st0 ops = (.error err, st0) := by
  simp [execBatchAtomic, hErr]

/-- Inductive invariant preservation across any finite successful trace `execTrace`. -/
theorem execTrace_preserves_invariant {State Op Err : Type}
    {step : State → Op → Except Err State} {Inv : State → Prop}
    (hStep : ∀ s op s', Inv s → step s op = .ok s' → Inv s')
    {s0 sFinal : State} {trace : List Op}
    (hInit : Inv s0)
    (hExec : execTrace step s0 trace = .ok sFinal) :
    Inv sFinal := by
  induction trace generalizing s0 with
  | nil =>
    simp only [execTrace] at hExec
    aeneas_unwrap at hExec
    subst hExec
    exact hInit
  | cons op ops ih =>
    simp only [execTrace, execStep] at hExec
    aeneas_unwrap at hExec
    rename_i s1 hStep1
    exact ih (hStep s0 op s1 hInit hStep1) hExec

/-- `execBatchAtomic` preserves `Inv` unconditionally (both on commit and on atomic rollback). -/
theorem execBatchAtomic_preserves_invariant {State Op Err : Type}
    {step : State → Op → Except Err State} {Inv : State → Prop}
    (hStep : ∀ s op s', Inv s → step s op = .ok s' → Inv s')
    {st0 : State} (hInit : Inv st0) (ops : List Op) :
    Inv (execBatchAtomic step st0 ops).2 := by
  unfold execBatchAtomic
  cases h : execTrace step st0 ops with
  | ok stFinal => exact execTrace_preserves_invariant hStep hInit h
  | error _ => exact hInit

/-- Cumulative authorized net outflow along an execution trace from `s`. -/
def cumulativeAuthorizedOutflow {State Op Err : Type}
    (step : State → Op → Except Err State)
    (authorizedNetOutflow : State → Op → Int) :
    State → List Op → Int
  | _, [] => 0
  | s, op :: ops =>
    match execStep step s op with
    | .ok s' => authorizedNetOutflow s op + cumulativeAuthorizedOutflow step authorizedNetOutflow s' ops
    | .error _ => 0

@[simp] theorem cumulativeAuthorizedOutflow_nil {State Op Err : Type}
    (step : State → Op → Except Err State)
    (authorizedNetOutflow : State → Op → Int) (s : State) :
    cumulativeAuthorizedOutflow step authorizedNetOutflow s [] = 0 := rfl

private theorem cumulativeAuthorizedOutflow_nonpos_of_adversarial {State Op Err : Type}
    {step : State → Op → Except Err State} {Inv : State → Prop}
    {authorizedNetOutflow : State → Op → Int}
    (hInvStep : ∀ s op s', Inv s → step s op = .ok s' → Inv s')
    {s0 sFinal : State} {ops : List Op}
    (hInit : Inv s0)
    (hExec : execTrace step s0 ops = .ok sFinal)
    (hAdv : ∀ s op, op ∈ ops → Inv s → authorizedNetOutflow s op ≤ 0) :
    cumulativeAuthorizedOutflow step authorizedNetOutflow s0 ops ≤ 0 := by
  induction ops generalizing s0 with
  | nil => simp
  | cons op rest ih =>
    simp only [execTrace, execStep] at hExec
    aeneas_unwrap at hExec
    rename_i s1 hStep1
    have hInv1 : Inv s1 := hInvStep s0 op s1 hInit hStep1
    have hHead : authorizedNetOutflow s0 op ≤ 0 := hAdv s0 op List.mem_cons_self hInit
    have hTail : cumulativeAuthorizedOutflow step authorizedNetOutflow s1 rest ≤ 0 :=
      ih hInv1 hExec (fun s o hMem hI => hAdv s o (List.mem_cons_of_mem op hMem) hI)
    simp only [cumulativeAuthorizedOutflow, execStep, hStep1]
    omega

/-- **Master Multi-Step No-External-Drain Theorem (`noExternalDrain_trace_master`):**
Parameterized by `protocolAssets : State → Int` and `authorizedNetOutflow : State → Op → Int`.
If every valid step from an `Inv`-satisfying state preserves `Inv` and satisfies the single-step
accounting bound `protocolAssets s' + authorizedNetOutflow s op ≥ protocolAssets s`, then across
ANY finite trace `ops : List Op` with `Inv s0` and `execTrace step s0 ops = .ok sFinal`:
1. `Inv sFinal` holds,
2. `protocolAssets sFinal + cumulativeAuthorizedOutflow step authorizedNetOutflow s0 ops ≥ protocolAssets s0`, AND
3. For any purely adversarial trace (where every `op ∈ ops` has `authorizedNetOutflow s op ≤ 0`),
   `protocolAssets sFinal ≥ protocolAssets s0` (**zero unbacked protocol drain across arbitrary multi-step traces!**). -/
theorem noExternalDrain_trace_master {State Op Err : Type}
    {step : State → Op → Except Err State}
    {Inv : State → Prop}
    (protocolAssets : State → Int)
    (authorizedNetOutflow : State → Op → Int)
    (hInvStep : ∀ s op s', Inv s → step s op = .ok s' → Inv s')
    (hAssetStep : ∀ s op s', Inv s → step s op = .ok s' →
      protocolAssets s' + authorizedNetOutflow s op ≥ protocolAssets s)
    {s0 sFinal : State} {ops : List Op}
    (hInit : Inv s0)
    (hExec : execTrace step s0 ops = .ok sFinal) :
    Inv sFinal ∧
    protocolAssets sFinal + cumulativeAuthorizedOutflow step authorizedNetOutflow s0 ops ≥
      protocolAssets s0 ∧
    ((∀ s op, op ∈ ops → Inv s → authorizedNetOutflow s op ≤ 0) →
      protocolAssets sFinal ≥ protocolAssets s0) := by
  have hInvFinal : Inv sFinal := execTrace_preserves_invariant hInvStep hInit hExec
  have hCumBound :
      protocolAssets sFinal + cumulativeAuthorizedOutflow step authorizedNetOutflow s0 ops ≥
        protocolAssets s0 := by
    induction ops generalizing s0 with
    | nil =>
      simp only [execTrace] at hExec
      aeneas_unwrap at hExec
      subst hExec
      simp
    | cons op rest ih =>
      simp only [execTrace, execStep] at hExec
      aeneas_unwrap at hExec
      rename_i s1 hStep1
      have hInv1 : Inv s1 := hInvStep s0 op s1 hInit hStep1
      have hStepBound := hAssetStep s0 op s1 hInit hStep1
      have hTailBound := ih hInv1 hExec
      simp only [cumulativeAuthorizedOutflow, execStep, hStep1]
      omega
  refine ⟨hInvFinal, hCumBound, fun hAdv => ?_⟩
  have hNonpos := cumulativeAuthorizedOutflow_nonpos_of_adversarial hInvStep hInit hExec hAdv
  omega

/-- Resilient transaction-sequence execution: failed operations roll back atomically to the
pre-step state while subsequent operations continue executing (matching multi-tx ledger traces). -/
def execTraceResilient {State Op Err : Type} (step : State → Op → Except Err State) :
    State → List Op → State
  | s, [] => s
  | s, op :: ops =>
    let nextS := (execBatchAtomic step s [op]).2
    execTraceResilient step nextS ops

/-- Resilient adversarial trace theorem: across any multi-transaction trace mixing failing exploit
attempts (atomic rollback) and succeeding adversarial calls (`authorizedNetOutflow ≤ 0`),
`Inv` is preserved and `protocolAssets` never decreases. -/
theorem noExternalDrain_resilient_adversarial_trace {State Op Err : Type}
    {step : State → Op → Except Err State}
    {Inv : State → Prop}
    (protocolAssets : State → Int)
    (authorizedNetOutflow : State → Op → Int)
    (hInvStep : ∀ s op s', Inv s → step s op = .ok s' → Inv s')
    (hAssetStep : ∀ s op s', Inv s → step s op = .ok s' →
      protocolAssets s' + authorizedNetOutflow s op ≥ protocolAssets s)
    {s0 : State} {ops : List Op}
    (hInit : Inv s0)
    (hAdv : ∀ s op, op ∈ ops → Inv s → authorizedNetOutflow s op ≤ 0) :
    let sFinal := execTraceResilient step s0 ops
    Inv sFinal ∧ protocolAssets sFinal ≥ protocolAssets s0 := by
  induction ops generalizing s0 with
  | nil => exact ⟨hInit, Int.le_refl _⟩
  | cons op rest ih =>
    dsimp only [execTraceResilient]
    have hNext : Inv (execBatchAtomic step s0 [op]).2 ∧
        protocolAssets (execBatchAtomic step s0 [op]).2 ≥ protocolAssets s0 := by
      unfold execBatchAtomic
      simp only [execTrace, execStep, Bind.bind, Except.bind]
      cases hS : step s0 op with
      | error _ => exact ⟨hInit, Int.le_refl _⟩
      | ok s1 =>
        dsimp only
        have hI1 := hInvStep s0 op s1 hInit hS
        have hA1 := hAssetStep s0 op s1 hInit hS
        have hLe0 := hAdv s0 op List.mem_cons_self hInit
        exact ⟨hI1, by omega⟩
    obtain ⟨hInvRest, hAssetRest⟩ := ih hNext.1
      (fun s o hMem hI => hAdv s o (List.mem_cons_of_mem op hMem) hI)
    exact ⟨hInvRest, by omega⟩

/-! ### Concrete Multi-Step Non-Vacuity Witness for `ProtocolMachine` -/

private structure SampleVaultState where
  reserves : Int
  totalShares : Int
  paused : Bool
  deriving DecidableEq, Repr

private inductive SampleVaultOp where
  | deposit (amt : Int)
  | authorizedWithdraw (amt : Int)
  | adversarialDonate (amt : Int)
  | adversarialUnauthorizedDrain (amt : Int)
  | adversarialPoke
  deriving DecidableEq, Repr

private def sampleVaultStep (s : SampleVaultState) : SampleVaultOp → Except String SampleVaultState
  | .deposit amt =>
    if s.paused || amt ≤ 0 then .error "invalid deposit"
    else .ok { s with reserves := s.reserves + amt, totalShares := s.totalShares + amt }
  | .authorizedWithdraw amt =>
    if s.paused || amt ≤ 0 || s.reserves < amt || s.totalShares < amt then .error "invalid withdraw"
    else .ok { s with reserves := s.reserves - amt, totalShares := s.totalShares - amt }
  | .adversarialDonate amt =>
    if amt < 0 then .error "negative donation"
    else .ok { s with reserves := s.reserves + amt }
  | .adversarialUnauthorizedDrain _ =>
    .error "unauthorized"
  | .adversarialPoke =>
    .ok s

private def sampleVaultInv (s : SampleVaultState) : Prop :=
  0 ≤ s.totalShares ∧ s.totalShares ≤ s.reserves

private def sampleAuthorizedOutflow (_ : SampleVaultState) : SampleVaultOp → Int
  | .authorizedWithdraw amt => amt
  | .deposit amt => -amt
  | _ => 0

private theorem sampleVaultStep_sound (s : SampleVaultState) (op : SampleVaultOp) (s' : SampleVaultState)
    (hInv : sampleVaultInv s) (hStep : sampleVaultStep s op = .ok s') :
    sampleVaultInv s' ∧ s'.reserves + sampleAuthorizedOutflow s op ≥ s.reserves := by
  rcases hInv with ⟨hSh0, hResGe⟩
  cases op with
  | deposit amt =>
    simp only [sampleVaultStep] at hStep
    by_cases hBad : (s.paused || decide (amt ≤ 0)) = true
    · simp [hBad] at hStep
    · simp only [hBad, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hStep
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hBad
      have hPos : 0 < amt := by omega
      subst s'
      exact ⟨⟨by dsimp; omega, by dsimp; omega⟩, by simp [sampleAuthorizedOutflow]⟩
  | authorizedWithdraw amt =>
    simp only [sampleVaultStep] at hStep
    by_cases hBad : (s.paused || decide (amt ≤ 0) || decide (s.reserves < amt) ||
        decide (s.totalShares < amt)) = true
    · simp [hBad] at hStep
    · simp only [hBad, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hStep
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hBad
      rcases hBad with ⟨⟨⟨_, hAmtPos⟩, hResOk⟩, hShOk⟩
      subst s'
      exact ⟨⟨by dsimp; omega, by dsimp; omega⟩, by simp [sampleAuthorizedOutflow]⟩
  | adversarialDonate amt =>
    simp only [sampleVaultStep] at hStep
    aeneas_unwrap at hStep
    subst s'
    exact ⟨⟨hSh0, by dsimp; omega⟩, by simp [sampleAuthorizedOutflow]; omega⟩
  | adversarialUnauthorizedDrain _ =>
    simp [sampleVaultStep] at hStep
  | adversarialPoke =>
    simp only [sampleVaultStep, Except.ok.injEq] at hStep
    subst s'
    exact ⟨⟨hSh0, hResGe⟩, by simp [sampleAuthorizedOutflow]⟩

/-- Concrete multi-step non-vacuity witness for `ProtocolMachine`:
1. Mixed 4-step trace (`deposit 300`, `authorizedWithdraw 150`, `adversarialDonate 25`, `adversarialPoke`)
   from `reserves = 1000` commits to `reserves = 1175` and satisfies `noExternalDrain_trace_master`,
2. Purely adversarial 3-step trace (`deposit 50`, `adversarialDonate 20`, `adversarialPoke`) satisfies
   `sAdvFinal.reserves ≥ 1000` (`1070 ≥ 1000`), and
3. Atomic batch `[deposit 500, adversarialUnauthorizedDrain 900]` rolls back atomically to the
   exact initial state `s0` despite step 1 mutating state. -/
theorem protocolMachine_nonvacuous :
    let s0 : SampleVaultState := { reserves := 1000, totalShares := 1000, paused := false }
    let mixedTrace : List SampleVaultOp :=
      [.deposit 300, .authorizedWithdraw 150, .adversarialDonate 25, .adversarialPoke]
    let advTrace : List SampleVaultOp :=
      [.deposit 50, .adversarialDonate 20, .adversarialPoke]
    let failingBatch : List SampleVaultOp :=
      [.deposit 500, .adversarialUnauthorizedDrain 900]
    (∃ sFinal,
      execTrace sampleVaultStep s0 mixedTrace = .ok sFinal ∧
      sFinal.reserves = 1175 ∧
      sampleVaultInv sFinal ∧
      sFinal.reserves + cumulativeAuthorizedOutflow sampleVaultStep sampleAuthorizedOutflow s0 mixedTrace ≥
        s0.reserves) ∧
    (∃ sAdvFinal,
      execTrace sampleVaultStep s0 advTrace = .ok sAdvFinal ∧
      sAdvFinal.reserves = 1070 ∧
      sAdvFinal.reserves ≥ s0.reserves) ∧
    execBatchAtomic sampleVaultStep s0 failingBatch = (.error "unauthorized", s0) := by
  intro s0 mixedTrace advTrace failingBatch
  have hInit : sampleVaultInv s0 := ⟨by decide, by decide⟩
  have hMixedExec : execTrace sampleVaultStep s0 mixedTrace =
      .ok { reserves := 1175, totalShares := 1150, paused := false } := by decide
  have hAdvExec : execTrace sampleVaultStep s0 advTrace =
      .ok { reserves := 1070, totalShares := 1050, paused := false } := by decide
  have hMixedMaster := noExternalDrain_trace_master
    SampleVaultState.reserves sampleAuthorizedOutflow
    (fun s op s' hI hS => (sampleVaultStep_sound s op s' hI hS).1)
    (fun s op s' hI hS => (sampleVaultStep_sound s op s' hI hS).2)
    hInit hMixedExec
  have hAdvMaster := noExternalDrain_trace_master
    SampleVaultState.reserves sampleAuthorizedOutflow
    (fun s op s' hI hS => (sampleVaultStep_sound s op s' hI hS).1)
    (fun s op s' hI hS => (sampleVaultStep_sound s op s' hI hS).2)
    hInit hAdvExec
  have hAdvNonpos : ∀ s op, op ∈ advTrace → sampleVaultInv s → sampleAuthorizedOutflow s op ≤ 0 := by
    intro s op hMem _
    simp only [advTrace, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl <;> (dsimp [sampleAuthorizedOutflow]; decide)
  refine ⟨⟨_, hMixedExec, rfl, hMixedMaster.1, hMixedMaster.2.1⟩,
    ⟨_, hAdvExec, rfl, hAdvMaster.2.2 hAdvNonpos⟩,
    by decide⟩

end ProtocolMachine

export ProtocolMachine (
  execStep
  execTrace
  execBatchAtomic
  execBatchAtomic_ok
  execBatchAtomic_error_rolls_back
  execTrace_preserves_invariant
  execBatchAtomic_preserves_invariant
  cumulativeAuthorizedOutflow
  noExternalDrain_trace_master
  execTraceResilient
  noExternalDrain_resilient_adversarial_trace
  protocolMachine_nonvacuous
)

end SorobanLeanAeneas.Patterns

#assert_module_standard_axioms
