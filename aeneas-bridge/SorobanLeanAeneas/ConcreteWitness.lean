import SorobanLeanAeneas.CrossContract

/-! # Parameterized Concrete Non-Vacuity Witness Steppers

Collapses concrete-witness host boilerplate across downstream audits into reusable,
parameterized steppers over `PermissiveCtx` and `WellFormedSacToken`:
- `WellFormedSacToken`: parameterized SAC token invariant (`tok`, `parties`, `ttl`, `st`, `bals`)
- `extend` / `balance` / `spend` / `receive` / `transfer` steppers
- `authorize` steppers (direct invoker, invoker-grant suffix, source root grant, `ledgerCall_ok`)
- `approve` / `allowance` / `transferFrom` steppers (`HostBridge.tokenTransferFrom` and nested)
- `storageSet` / `storageSetOn` / `nestedStorageSet` / `invokeWriteEmit` / `invokeTransferWriteEmit`
- `lookup_wasm_executable_ok` for `AddressExecutable.lookup`
-/

namespace SorobanLeanAeneas.ConcreteWitness

open Aeneas Aeneas.Std Result
open SorobanLean.Host
open SorobanLean.SDK
open SorobanLeanAeneas.HostBridge
open SorobanLeanAeneas.SacConservation
open SorobanLeanAeneas.CrossContract

/-! ## 1. Permissive Context & Parameterized `WellFormedSacToken` -/

/-- Context invariant for concrete host witnesses: `ctx.contractId = tok`, permissive
`.readWrite` footprints on both contract storage and TTL storage, and a live TTL horizon
exceeding `SacContractBalance.balanceThreshold` (`501120`, which also exceeds
`StellarAsset.extend`'s `103680`). -/
structure PermissiveCtx (ctx : LedgerState.Context) (tok : Auth.ContractId) (ttl : UInt32) : Prop where
  contractEq : ctx.contractId = tok
  storagePermits : ∀ slot, ctx.storage.footprint slot = some .readWrite
  ttlPermits : ∀ slot, ctx.ttlContext.footprint slot = some .readWrite
  ttlFresh : ctx.time.sequence.toNat + 501120 < ttl.toNat

theorem PermissiveCtx.withContract {ctx : LedgerState.Context} {tok : Auth.ContractId} {ttl : UInt32}
    (hCtx : PermissiveCtx ctx tok ttl) (other : Auth.ContractId) :
    PermissiveCtx (withContractCtx ctx other) other ttl where
  contractEq := rfl
  storagePermits := hCtx.storagePermits
  ttlPermits := hCtx.ttlPermits
  ttlFresh := hCtx.ttlFresh

/-- Invariant certifying that a SAC token `tok` has `signedAuthorization = none`, live
`.stellarAsset` TTL `ttl`, `.native` metadata, no executable references in storage/TTL, and
valid authorized `SacContractBalance` entries matching `bals` for every address in `parties`. -/
structure WellFormedSacToken (tok : Auth.ContractId) (parties : List Auth.ContractId)
    (ttl : UInt32) (st : LedgerState.State) (bals : Auth.ContractId → Int) : Prop where
  noSigned : st.signedAuthorization = none
  ttlLive : st.contractTtl (ContractTtl.slot (.instance tok)) = some ⟨.instance .stellarAsset, some ttl⟩
  noRef : ∀ cid ref, st.store ⟨cid, .persistent, .executableTag ref⟩ = none
  noRefTtl : ∀ ref, st.contractTtl (ContractTtl.slot (.reference ref)) = none
  hasAsset : st.store ⟨tok, .instance, SacMetadata.assetKey⟩ = some ⟨SacMetadata.encodeAsset .native, none⟩
  hasMeta : st.store ⟨tok, .instance, SacMetadata.metadataKey⟩ = some ⟨SacMetadata.encodeText (SacMetadata.text .native), none⟩
  hasBal : ∀ owner, owner ∈ parties →
    st.store ⟨tok, .persistent, SacContractBalance.key owner⟩ =
      some ⟨SacContractBalance.encode ⟨bals owner, true, false⟩, some ttl⟩ ∧
    SacContractBalance.Fits (bals owner)

/-- Pure balance-map update after transferring `amt` from `src` to `dst`. -/
def updateBal (bals : Auth.ContractId → Int) (src dst : Auth.ContractId) (amt : Int) :
    Auth.ContractId → Int :=
  fun p => if p = src then (if p = dst then bals p else bals p - amt)
           else if p = dst then bals p + amt else bals p

theorem WellFormedSacToken.withAuth {tok parties ttl st bals}
    (hWf : WellFormedSacToken tok parties ttl st bals) (auth' : SourceAccountAuth.State) :
    WellFormedSacToken tok parties ttl { st with auth := auth' } bals :=
  ⟨hWf.noSigned, hWf.ttlLive, hWf.noRef, hWf.noRefTtl, hWf.hasAsset, hWf.hasMeta, hWf.hasBal⟩

theorem WellFormedSacToken.withEvents {tok parties ttl st bals}
    (hWf : WellFormedSacToken tok parties ttl st bals) (events' : Events.Buffer) :
    WellFormedSacToken tok parties ttl { st with events := events' } bals :=
  ⟨hWf.noSigned, hWf.ttlLive, hWf.noRef, hWf.noRefTtl, hWf.hasAsset, hWf.hasMeta, hWf.hasBal⟩

theorem WellFormedSacToken.of_other_contract_store {tok parties ttl st st' bals}
    (hWf : WellFormedSacToken tok parties ttl st bals)
    (hNoSigned : st'.signedAuthorization = none)
    (hTtl : st'.contractTtl = st.contractTtl)
    (hNoRef : ∀ cid ref, st'.store ⟨cid, .persistent, .executableTag ref⟩ = none)
    (hStore : ∀ slot : Storage.Slot Auth.ContractId RuntimeVal,
      slot.contract = tok → st'.store slot = st.store slot) :
    WellFormedSacToken tok parties ttl st' bals :=
  ⟨hNoSigned, by rw [hTtl]; exact hWf.ttlLive, hNoRef,
    fun ref => by rw [hTtl]; exact hWf.noRefTtl ref,
    by rw [hStore _ rfl]; exact hWf.hasAsset,
    by rw [hStore _ rfl]; exact hWf.hasMeta,
    fun owner hIn => by rw [hStore _ rfl]; exact hWf.hasBal owner hIn⟩

theorem WellFormedSacToken.of_nonTemp_store {tok parties ttl st st' bals}
    (hWf : WellFormedSacToken tok parties ttl st bals)
    (hNoSigned : st'.signedAuthorization = none)
    (hTtl : st'.contractTtl = st.contractTtl)
    (hNonTemp : ∀ slot : Storage.Slot Auth.ContractId RuntimeVal,
      slot.durability ≠ .temporary → st'.store slot = st.store slot) :
    WellFormedSacToken tok parties ttl st' bals :=
  ⟨hNoSigned, by rw [hTtl]; exact hWf.ttlLive,
    fun cid ref => by rw [hNonTemp _ (by simp)]; exact hWf.noRef cid ref,
    fun ref => by rw [hTtl]; exact hWf.noRefTtl ref,
    by rw [hNonTemp _ (by simp)]; exact hWf.hasAsset,
    by rw [hNonTemp _ (by simp)]; exact hWf.hasMeta,
    fun owner hIn => by rw [hNonTemp _ (by simp)]; exact hWf.hasBal owner hIn⟩

theorem WellFormedSacToken.updateSlot_bal {tok parties ttl st bals}
    (hWf : WellFormedSacToken tok parties ttl st bals)
    (who : Auth.ContractId) {newBal : Int} (hFits : SacContractBalance.Fits newBal) :
    let store' := Storage.updateSlot st.store
      ⟨tok, .persistent, SacContractBalance.key who⟩
      (some ⟨SacContractBalance.encode ⟨newBal, true, false⟩, some ttl⟩)
    WellFormedSacToken tok parties ttl { st with store := store' }
      (fun p => if p = who then newBal else bals p) := by
  intro store'
  refine ⟨hWf.noSigned, hWf.ttlLive, ?_, hWf.noRefTtl, ?_, ?_, ?_⟩
  · intro cid ref
    have hNe : (⟨cid, .persistent, .executableTag ref⟩ :
        Storage.Slot Auth.ContractId RuntimeVal) ≠
        ⟨tok, .persistent, SacContractBalance.key who⟩ := by intro h; cases h
    simp [store', Storage.updateSlot, hNe, hWf.noRef cid ref]
  · have hNe : (⟨tok, .instance, SacMetadata.assetKey⟩ :
        Storage.Slot Auth.ContractId RuntimeVal) ≠
        ⟨tok, .persistent, SacContractBalance.key who⟩ := by intro h; cases h
    simp [store', Storage.updateSlot, hNe, hWf.hasAsset]
  · have hNe : (⟨tok, .instance, SacMetadata.metadataKey⟩ :
        Storage.Slot Auth.ContractId RuntimeVal) ≠
        ⟨tok, .persistent, SacContractBalance.key who⟩ := by intro h; cases h
    simp [store', Storage.updateSlot, hNe, hWf.hasMeta]
  · intro owner hIn
    by_cases hEq : owner = who
    · subst hEq; exact ⟨by simp [store'], by simpa using hFits⟩
    · simp [store', Storage.updateSlot, sacRawSlot_ne_of_ne hEq, hEq]
      exact hWf.hasBal owner hIn

/-! ## 2. Concrete `extend` & `balance` Steppers -/

theorem sacExtend_at_ttl {ctx : LedgerState.Context} {tok : Auth.ContractId} {ttl : UInt32}
    {st : LedgerState.State}
    (hCid : ctx.contractId = tok)
    (hPerm : ∀ slot, ctx.ttlContext.footprint slot = some .readWrite)
    (hFresh : ctx.time.sequence.toNat + 103680 < ttl.toNat)
    (hTtlLive : st.contractTtl (ContractTtl.slot (.instance tok)) = some ⟨.instance .stellarAsset, some ttl⟩)
    (hNoRef : ∀ cid ref, st.store ⟨cid, .persistent, .executableTag ref⟩ = none)
    (hNoRefTtl : ∀ ref, st.contractTtl (ContractTtl.slot (.reference ref)) = none) :
    StellarAsset.extend ctx st = .ok st := by
  have hEff : LedgerState.effectiveReferences st.store st.contractTtl (ContractTtl.slot (.instance tok)) =
      some ⟨.instance .stellarAsset, some ttl⟩ := by
    rw [LedgerState.effectiveReferences, LedgerState.projectReferences]
    exact hTtlLive
  have hInst : ContractTtl.extendInstance ctx.ttlContext
      (LedgerState.effectiveReferences st.store st.contractTtl) ctx.time tok (6 * 17280) (7 * 17280) =
      .ok (LedgerState.effectiveReferences st.store st.contractTtl) := by
    rw [ContractTtl.extend_instance_spec, Storage.extend_contract_data_ttl_spec]
    have hOrd : ¬ ((7 * 17280 : UInt32).toNat < (6 * 17280 : UInt32).toNat) := by decide
    have hEnf : Storage.enforce ctx.ttlContext (ctx.ttlContext.slot .persistent (.instance tok)) .readOnly =
        .ok () := by
      simp [Storage.enforce, Storage.Access.permits, hPerm]
    have hSeqLe : ¬ (ttl.toNat < ctx.time.sequence.toNat) := by omega
    have hPrep : Storage.prepareTtl ctx.ttlContext
        (LedgerState.effectiveReferences st.store st.contractTtl) ctx.time
        (ctx.ttlContext.slot .persistent (.instance tok)) (7 * 17280) =
        .ok ⟨.instance .stellarAsset, ttl⟩ := by
      unfold Storage.prepareTtl
      have hSlotEq : ctx.ttlContext.slot .persistent (.instance tok) = ContractTtl.slot (.instance tok) := rfl
      rw [hEnf, hSlotEq, hEff]
      simp [hSeqLe, ContractTtl.slot]
    have hGe : ¬ (({ value := ContractTtl.Payload.instance .stellarAsset, liveUntil := ttl } :
        Storage.TtlEntry ContractTtl.Payload).remaining ctx.time ≤ (6 * 17280 : UInt32).toNat) := by
      dsimp only [Storage.TtlEntry.remaining]; change ¬ (ttl.toNat - ctx.time.sequence.toNat ≤ 103680); omega
    simp only [hOrd, ↓reduceIte, hPrep, Except.map, Except.mapError, hGe]
    rfl
  have hLoad : ContractTtl.loadInstance ctx.ttlContext
      (LedgerState.effectiveReferences st.store st.contractTtl) tok = .ok .stellarAsset :=
    ContractTtl.load_instance_present _ _ _ _ (some ttl)
      (by simp [Storage.enforce, Storage.Access.permits, hPerm]) hEff
  have hCode : ContractTtl.extendCode ctx.ttlContext
      (LedgerState.effectiveReferences st.store st.contractTtl) ctx.time tok (6 * 17280) (7 * 17280) =
      .ok (LedgerState.effectiveReferences st.store st.contractTtl) := by
    unfold ContractTtl.extendCode
    exact ContractTtl.extend_executable_asset _ _ _ _ _ hLoad
  have hBoth : ContractTtl.extendBoth ctx.ttlContext
      (LedgerState.effectiveReferences st.store st.contractTtl) ctx.time tok (6 * 17280) (7 * 17280) =
      .ok (LedgerState.effectiveReferences st.store st.contractTtl) := by
    rw [ContractTtl.extend_both_spec, hInst]; exact hCode
  have hEffEq : LedgerState.effectiveReferences st.store st.contractTtl = st.contractTtl := by
    funext slot
    rcases slot with ⟨c, dur, key⟩
    cases dur <;> cases key <;> try rfl
    rename_i ref
    rcases ref with ⟨ow, tag⟩
    cases ow with
    | contractAddress cid =>
      simp only [LedgerState.effectiveReferences, LedgerState.projectReferences,
        LedgerState.slotOfRef, LedgerState.projectStorage, LedgerState.refOfSlot]
      rw [hNoRefTtl ⟨.contractAddress cid, tag⟩]
      simp [hNoRef cid tag]
    | _ => rfl
  unfold StellarAsset.extend
  dsimp only
  rw [hCid, hBoth, hEffEq]
  rfl

theorem sacExtend_wellFormed {ctx : LedgerState.Context} {tok : Auth.ContractId}
    {parties : List Auth.ContractId} {ttl : UInt32} {st : LedgerState.State} {bals : Auth.ContractId → Int}
    (hCtx : PermissiveCtx ctx tok ttl)
    (hWf : WellFormedSacToken tok parties ttl st bals) :
    StellarAsset.extend ctx st = .ok st :=
  sacExtend_at_ttl hCtx.contractEq hCtx.ttlPermits (by have := hCtx.ttlFresh; omega)
    hWf.ttlLive hWf.noRef hWf.noRefTtl

theorem sacBalanceRead_at {sctx : LedgerState.StorageContext} {store : LedgerState.Store}
    {owner : Auth.ContractId} {v : SacContractBalance.BalanceValue} {entryTtl : Option UInt32}
    (hPerm : ∀ slot, sctx.footprint slot = some .readWrite)
    (hFits : SacContractBalance.Fits v.amount)
    (hSlot : store (sctx.slot .persistent (SacContractBalance.key owner)) =
      some ⟨SacContractBalance.encode v, entryTtl⟩) :
    SacContractBalance.read sctx store owner = .ok (some v) := by
  have hRaw : SacContractBalance.readRaw sctx store owner = .ok (some (SacContractBalance.encode v)) := by
    simp [SacContractBalance.readRaw, SacContractBalance.readLedgerSlot,
      Storage.enforce, Storage.Access.permits, hPerm, Storage.valueAt, hSlot,
      Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure]
  simp [SacContractBalance.read, hRaw, SacContractBalance.decode_encode v hFits,
    Bind.bind, Except.bind, Option.mapM, Functor.map, Except.map]

theorem sacBalanceRead_wellFormed {ctx : LedgerState.Context} {tok : Auth.ContractId}
    {parties : List Auth.ContractId} {ttl : UInt32} {st : LedgerState.State} {bals : Auth.ContractId → Int}
    (hCtx : PermissiveCtx ctx tok ttl)
    (hWf : WellFormedSacToken tok parties ttl st bals)
    {owner : Auth.ContractId} (hOwn : owner ∈ parties) :
    SacContractBalance.read ctx.storage st.store owner = .ok (some ⟨bals owner, true, false⟩) := by
  obtain ⟨hSlot, hFits⟩ := hWf.hasBal owner hOwn
  have hCid : ctx.storage.currentContract = tok := hCtx.contractEq
  exact sacBalanceRead_at (entryTtl := some ttl) hCtx.storagePermits hFits
    (by simpa [Storage.Context.slot, hCid] using hSlot)

theorem sacBalanceExtend_noop {sctx : LedgerState.StorageContext} {time : Storage.LedgerTime}
    {store : LedgerState.Store} {owner : Auth.ContractId} {v : RuntimeVal} {ttl : UInt32}
    (hPerm : ∀ slot, sctx.footprint slot = some .readWrite)
    (hFresh : time.sequence.toNat + 501120 < ttl.toNat)
    (hSlot : store (sctx.slot .persistent (SacContractBalance.key owner)) = some ⟨v, some ttl⟩) :
    SacContractBalance.extend sctx time store owner = .ok store := by
  unfold SacContractBalance.extend
  rw [Storage.extend_contract_data_ttl_spec]
  have hOrd : ¬ (SacContractBalance.balanceExtension.toNat < SacContractBalance.balanceThreshold.toNat) := by
    unfold SacContractBalance.balanceExtension SacContractBalance.balanceThreshold; decide
  have hEnf : Storage.enforce sctx (sctx.slot .persistent (SacContractBalance.key owner)) .readOnly = .ok () := by
    simp [Storage.enforce, Storage.Access.permits, hPerm]
  have hSeqLe : ¬ (ttl.toNat < time.sequence.toNat) := by omega
  have hPrep : Storage.prepareTtl sctx store time
      (sctx.slot .persistent (SacContractBalance.key owner)) SacContractBalance.balanceExtension =
      .ok ⟨v, ttl⟩ := by
    unfold Storage.prepareTtl
    rw [hEnf, hSlot]
    simp [Storage.Context.slot, hSeqLe]
  have hThresh : SacContractBalance.balanceThreshold.toNat = 501120 := by
    unfold SacContractBalance.balanceThreshold; decide
  have hGe : ¬ (({ value := v, liveUntil := ttl } : Storage.TtlEntry RuntimeVal).remaining time ≤
      SacContractBalance.balanceThreshold.toNat) := by
    dsimp only [Storage.TtlEntry.remaining]; rw [hThresh]; omega
  simp only [hOrd, ↓reduceIte, hPrep, Except.map, Except.mapError, hGe]
  rfl

theorem tokenBalance_wellFormed {env : EnvState} {tok : Auth.ContractId}
    {parties : List Auth.ContractId} {ttl : UInt32} {bals : Auth.ContractId → Int}
    (hCtx : PermissiveCtx env.ctx tok ttl)
    (hWf : WellFormedSacToken tok parties ttl env.state bals)
    {owner : Auth.ContractId} (hOwn : owner ∈ parties) :
    HostBridge.tokenBalance env (.contract owner) = ok (bals owner, env) := by
  have hExt := sacExtend_wellFormed hCtx hWf
  obtain ⟨hSlot, hFits⟩ := hWf.hasBal owner hOwn
  have hCid : env.ctx.storage.currentContract = tok := hCtx.contractEq
  have hSlot' : env.state.store (env.ctx.storage.slot .persistent (SacContractBalance.key owner)) =
      some ⟨SacContractBalance.encode ⟨bals owner, true, false⟩, some ttl⟩ := by
    simpa [Storage.Context.slot, hCid] using hSlot
  have hReadRaw : SacContractBalance.readRaw env.ctx.storage env.state.store owner =
      .ok (some (SacContractBalance.encode ⟨bals owner, true, false⟩)) := by
    simp [SacContractBalance.readRaw, SacContractBalance.readLedgerSlot,
      Storage.enforce, Storage.Access.permits, hCtx.storagePermits, Storage.valueAt, hSlot',
      Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure]
  have hExtBal := sacBalanceExtend_noop hCtx.storagePermits hCtx.ttlFresh hSlot'
  have hCb := SacContractBalance.balance_present env.ctx.storage env.ctx.time env.state.store
    env.state.store owner _ ⟨bals owner, true, false⟩ hReadRaw
    (SacContractBalance.decode_encode _ hFits) hExtBal
  have hRaw : StellarAsset.rawBalance env.ctx env.state (.contract owner) = .ok (bals owner, env.state) := by
    simp [StellarAsset.rawBalance, hCb, Except.map]
  simp [HostBridge.tokenBalance, HostBridge.liftHost, StellarAsset.balance,
    hExt, hRaw, Bind.bind, Except.bind, Except.map]

/-! ## 3. Concrete `spend`, `receive`, Metadata, Events & `transfer` Steppers -/

theorem sacPutAndExtend_wellFormed {ctx : LedgerState.Context} {tok : Auth.ContractId} {ttl : UInt32}
    (hCtx : PermissiveCtx ctx tok ttl)
    (owner : Auth.ContractId) (store : LedgerState.Store) (vOld vNew : RuntimeVal)
    (hSlot : store ⟨tok, .persistent, SacContractBalance.key owner⟩ = some ⟨vOld, some ttl⟩) :
    let store' := Storage.updateSlot store
      ⟨tok, .persistent, SacContractBalance.key owner⟩ (some ⟨vNew, some ttl⟩)
    ((Storage.putContractData ctx.storage store .persistent (SacContractBalance.key owner) vNew).mapError
        HostError.ofStorageError >>= fun updatedStore =>
      SacContractBalance.extend ctx.storage ctx.time updatedStore owner) = .ok store' := by
  intro store'
  have hCid : ctx.storage.currentContract = tok := hCtx.contractEq
  have hSlotCtx : ctx.storage.slot .persistent (SacContractBalance.key owner) =
      ⟨tok, .persistent, SacContractBalance.key owner⟩ := by
    simp [Storage.Context.slot, hCid]
  have hPut : Storage.putContractData ctx.storage store .persistent
      (SacContractBalance.key owner) vNew = .ok store' := by
    simp [store', Storage.putContractData, Storage.enforce, Storage.Access.permits,
      hCtx.storagePermits, hSlotCtx, hSlot, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hSlot' : store' (ctx.storage.slot .persistent (SacContractBalance.key owner)) = some ⟨vNew, some ttl⟩ := by
    rw [hSlotCtx]; simp [store']
  rw [hPut]
  simp only [Except.mapError]
  exact sacBalanceExtend_noop hCtx.storagePermits hCtx.ttlFresh hSlot'

private theorem sacSpend_unfold (ctx : Storage.Context Auth.ContractId RuntimeVal) (time : Storage.LedgerTime)
    (store : LedgerState.Store) (owner : Auth.ContractId) (amount : Int)
    (authRequired : SacContractBalance.IssuerFlag) :
    SacContractBalance.spend ctx time store owner amount authRequired =
      ((do unless ← SacContractBalance.authorized ctx store owner authRequired do throw (.hostError 0 11)) >>=
       fun _ =>
         do
           match ← SacContractBalance.read ctx store owner with
           | none =>
             if amount > 0 then throw (.hostError 0 10)
             else return store
           | some value =>
             if value.amount < amount then throw (.hostError 0 10)
             let updated := value.amount - amount
             if SacContractBalance.Fits updated then
               (do
                 let updatedStore ← (Storage.putContractData ctx store .persistent
                   (SacContractBalance.key owner)
                   (SacContractBalance.encode { value with amount := updated })).mapError HostError.ofStorageError
                 SacContractBalance.extend ctx time updatedStore owner)
             else throw (.hostError 0 12)) := rfl

private theorem sacReceive_unfold (ctx : Storage.Context Auth.ContractId RuntimeVal) (time : Storage.LedgerTime)
    (store : LedgerState.Store) (owner : Auth.ContractId) (amount : Int)
    (authRequired clawbackEnabled : SacContractBalance.IssuerFlag) :
    SacContractBalance.receive ctx time store owner amount authRequired clawbackEnabled =
      ((do unless ← SacContractBalance.authorized ctx store owner authRequired do throw (.hostError 0 11)) >>=
       fun _ =>
         do
           let value ← match ← SacContractBalance.read ctx store owner with
             | none => (clawbackEnabled ()).map fun flag => (⟨0, true, flag⟩ : SacContractBalance.BalanceValue)
             | some value => pure value
           let updated := value.amount + amount
           if SacContractBalance.Fits updated then
             (do
               let updatedStore ← (Storage.putContractData ctx store .persistent
                 (SacContractBalance.key owner)
                 (SacContractBalance.encode { value with amount := updated })).mapError HostError.ofStorageError
               SacContractBalance.extend ctx time updatedStore owner)
           else throw (.hostError 0 12)) := rfl

theorem sacSpend_wellFormed {ctx : LedgerState.Context} {tok : Auth.ContractId}
    {parties : List Auth.ContractId} {ttl : UInt32} {st : LedgerState.State} {bals : Auth.ContractId → Int}
    (hCtx : PermissiveCtx ctx tok ttl)
    (hWf : WellFormedSacToken tok parties ttl st bals)
    {src : Auth.ContractId} (hSrc : src ∈ parties) {amt : Int}
    (hLe : amt ≤ bals src) (hFits : SacContractBalance.Fits (bals src - amt)) :
    let store' := Storage.updateSlot st.store
      ⟨tok, .persistent, SacContractBalance.key src⟩
      (some ⟨SacContractBalance.encode ⟨bals src - amt, true, false⟩, some ttl⟩)
    StellarAsset.spend ctx st (.contract src) amt = .ok { st with store := store' } := by
  intro store'
  have hRead := sacBalanceRead_wellFormed hCtx hWf hSrc
  have hAuth : ∀ f, SacContractBalance.authorized ctx.storage st.store src f = .ok true :=
    fun f => SacContractBalance.authorized_present _ _ _ f _ hRead
  have hNotLt : ¬ (bals src < amt) := Int.not_lt.mpr hLe
  have hPutExt := sacPutAndExtend_wellFormed hCtx src st.store
    (SacContractBalance.encode ⟨bals src, true, false⟩)
    (SacContractBalance.encode ⟨bals src - amt, true, false⟩)
    (hWf.hasBal src hSrc).1
  unfold StellarAsset.spend
  dsimp only
  rw [sacSpend_unfold]
  simp only [hAuth, hRead, hNotLt, hFits, ↓reduceIte, Bind.bind, Except.bind]
  change (Except.map (fun store => { st with store })
    ((Storage.putContractData ctx.storage st.store .persistent (SacContractBalance.key src)
        (SacContractBalance.encode ⟨bals src - amt, true, false⟩)).mapError HostError.ofStorageError >>=
      fun updatedStore => SacContractBalance.extend ctx.storage ctx.time updatedStore src)) =
    .ok { st with store := store' }
  rw [hPutExt]; rfl

theorem sacReceive_wellFormed {ctx : LedgerState.Context} {tok : Auth.ContractId}
    {parties : List Auth.ContractId} {ttl : UInt32} {st : LedgerState.State} {bals : Auth.ContractId → Int}
    (hCtx : PermissiveCtx ctx tok ttl)
    (hWf : WellFormedSacToken tok parties ttl st bals)
    {dst : Auth.ContractId} (hDst : dst ∈ parties) {amt : Int}
    (hFits : SacContractBalance.Fits (bals dst + amt)) :
    let store' := Storage.updateSlot st.store
      ⟨tok, .persistent, SacContractBalance.key dst⟩
      (some ⟨SacContractBalance.encode ⟨bals dst + amt, true, false⟩, some ttl⟩)
    StellarAsset.receive ctx st (.contract dst) amt = .ok { st with store := store' } := by
  intro store'
  have hRead := sacBalanceRead_wellFormed hCtx hWf hDst
  have hAuth : ∀ f, SacContractBalance.authorized ctx.storage st.store dst f = .ok true :=
    fun f => SacContractBalance.authorized_present _ _ _ f _ hRead
  have hPutExt := sacPutAndExtend_wellFormed hCtx dst st.store
    (SacContractBalance.encode ⟨bals dst, true, false⟩)
    (SacContractBalance.encode ⟨bals dst + amt, true, false⟩)
    (hWf.hasBal dst hDst).1
  unfold StellarAsset.receive
  dsimp only
  rw [sacReceive_unfold]
  simp only [hAuth, hRead, hFits, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
  change (Except.map (fun store => { st with store })
    ((Storage.putContractData ctx.storage st.store .persistent (SacContractBalance.key dst)
        (SacContractBalance.encode ⟨bals dst + amt, true, false⟩)).mapError HostError.ofStorageError >>=
      fun updatedStore => SacContractBalance.extend ctx.storage ctx.time updatedStore dst)) =
    .ok { st with store := store' }
  rw [hPutExt]; rfl

theorem sacMetadata_wellFormed {ctx : LedgerState.Context} {tok : Auth.ContractId}
    {parties : List Auth.ContractId} {ttl : UInt32} {st : LedgerState.State} {bals : Auth.ContractId → Int}
    (hCtx : PermissiveCtx ctx tok ttl)
    (hWf : WellFormedSacToken tok parties ttl st bals) :
    SacMetadata.asset ctx.storage st.store = .ok .native ∧
    SacMetadata.metadata ctx.storage st.store = .ok (SacMetadata.text .native) := by
  have hCid : ctx.storage.currentContract = tok := hCtx.contractEq
  have hAsset : SacMetadata.read ctx.storage st.store SacMetadata.assetKey =
      .ok (SacMetadata.encodeAsset .native) := by
    simp [SacMetadata.read, Storage.getContractData, Storage.enforce, Storage.Access.permits,
      hCtx.storagePermits, Storage.Context.slot, hCid, Storage.valueAt, hWf.hasAsset,
      Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure]
  have hMeta : SacMetadata.read ctx.storage st.store SacMetadata.metadataKey =
      .ok (SacMetadata.encodeText (SacMetadata.text .native)) := by
    simp [SacMetadata.read, Storage.getContractData, Storage.enforce, Storage.Access.permits,
      hCtx.storagePermits, Storage.Context.slot, hCid, Storage.valueAt, hWf.hasMeta,
      Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure]
  exact ⟨by simp [SacMetadata.asset, hAsset, SacMetadata.decode_encode_asset .native, Except.bind],
         by simp [SacMetadata.metadata, hMeta, SacMetadata.decode_encode_text, Except.bind]⟩

theorem transferEvent_wellFormed {ctx : LedgerState.Context} {tok : Auth.ContractId}
    {parties : List Auth.ContractId} {ttl : UInt32} {st : LedgerState.State} {bals : Auth.ContractId → Int}
    (hCtx : PermissiveCtx ctx tok ttl)
    (hWf : WellFormedSacToken tok parties ttl st bals)
    (src dst : Auth.ContractId) (amt : Int) :
    let topics := [SacMetadata.symbolValue "transfer", (StellarAsset.Address.contract src).value,
      (StellarAsset.Address.contract dst).value, .string (SacMetadata.text .native).name]
    let payload := StellarAsset.amountData amt none
    StellarAsset.transferEvent ctx st (.contract src) (.contract dst) none amt =
      .ok (Events.record st.events ctx.contractId topics payload) := by
  obtain ⟨hAsset, hMeta⟩ := sacMetadata_wellFormed hCtx hWf
  have hDef : StellarAsset.transferEvent ctx st (.contract src) (.contract dst) none amt =
      (do
        let data := StellarAsset.amountData amt none
        let transfer := ([SacMetadata.symbolValue "transfer", (StellarAsset.Address.contract src).value,
          (StellarAsset.Address.contract dst).value], data)
        let (ts, pl) ←
          if (StellarAsset.Address.contract src) = .contract dst then pure transfer
          else if ← (SacMetadata.asset ctx.storage st.store).bind (fun _ => pure false) then
            pure ([SacMetadata.symbolValue "mint", (StellarAsset.Address.contract dst).value], data)
          else if ← (SacMetadata.asset ctx.storage st.store).bind (fun _ => pure false) then
            pure ([SacMetadata.symbolValue "burn", (StellarAsset.Address.contract src).value], StellarAsset.intValue amt)
          else pure transfer
        let metadata ← SacMetadata.metadata ctx.storage st.store
        return Events.record st.events ctx.contractId (ts ++ [.string metadata.name]) pl) := rfl
  rw [hDef]
  by_cases hEq : StellarAsset.Address.contract src = .contract dst <;>
    simp [hEq, hAsset, hMeta, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem stellarTransfer_wellFormed_ok {ctx : LedgerState.Context} {tok : Auth.ContractId}
    {parties : List Auth.ContractId} {ttl : UInt32} {st : LedgerState.State} {bals : Auth.ContractId → Int}
    {src dst : Auth.ContractId} {amt : Int} {auth' : SourceAccountAuth.State}
    (hCtx : PermissiveCtx ctx tok ttl)
    (hWf : WellFormedSacToken tok parties ttl st bals)
    (hSrc : src ∈ parties) (hDst : dst ∈ parties) (hNe : src ≠ dst)
    (hNonneg : 0 ≤ amt) (hLe : amt ≤ bals src)
    (hFitsSrc : SacContractBalance.Fits (bals src - amt))
    (hFitsDst : SacContractBalance.Fits (bals dst + amt))
    (hAuth : StellarAsset.authorize st (.contract src) (some ctx) = .ok { st with auth := auth' }) :
    ∃ st',
      StellarAsset.transfer ctx st (.contract src) (.contract dst) none amt = .ok st' ∧
      WellFormedSacToken tok parties ttl st' (updateBal bals src dst amt) ∧
      st'.auth = auth' ∧
      st'.contractTtl = st.contractTtl ∧
      st'.signedAuthorization = none ∧
      st'.events = Events.record st.events ctx.contractId
        [SacMetadata.symbolValue "transfer", (StellarAsset.Address.contract src).value,
          (StellarAsset.Address.contract dst).value, .string (SacMetadata.text .native).name]
        (StellarAsset.amountData amt none) ∧
      (∀ slot, slot.contract ≠ tok → st'.store slot = st.store slot) := by
  let stAuth : LedgerState.State := { st with auth := auth' }
  have hWfAuth := hWf.withAuth auth'
  have hExt := sacExtend_wellFormed hCtx hWfAuth
  have hSpend := sacSpend_wellFormed hCtx hWfAuth hSrc hLe hFitsSrc
  let stSpent : LedgerState.State := { stAuth with
    store := Storage.updateSlot st.store
      ⟨tok, .persistent, SacContractBalance.key src⟩
      (some ⟨SacContractBalance.encode ⟨bals src - amt, true, false⟩, some ttl⟩) }
  have hWfSpent := hWfAuth.updateSlot_bal src hFitsSrc
  have hDstBalEq : (fun p => if p = src then bals src - amt else bals p) dst = bals dst := by
    simp [Ne.symm hNe]
  have hFitsDst' : SacContractBalance.Fits ((fun p => if p = src then bals src - amt else bals p) dst + amt) := by
    rwa [hDstBalEq]
  have hRecv := sacReceive_wellFormed hCtx hWfSpent hDst hFitsDst'
  let stRecv : LedgerState.State := { stSpent with
    store := Storage.updateSlot stSpent.store
      ⟨tok, .persistent, SacContractBalance.key dst⟩
      (some ⟨SacContractBalance.encode ⟨(if dst = src then bals src - amt else bals dst) + amt, true, false⟩,
        some ttl⟩) }
  have hWfRecv0 := hWfSpent.updateSlot_bal dst hFitsDst'
  have hBalFunEq : (fun p => if p = dst then (if dst = src then bals src - amt else bals dst) + amt
      else if p = src then bals src - amt else bals p) = updateBal bals src dst amt := by
    funext p; unfold updateBal
    by_cases hPs : p = src
    · subst hPs; simp [hNe]
    · by_cases hPd : p = dst <;> simp [hPs, hPd, Ne.symm hNe]
  have hWfRecv : WellFormedSacToken tok parties ttl stRecv (updateBal bals src dst amt) := by
    simpa [hBalFunEq] using hWfRecv0
  have hEv := transferEvent_wellFormed hCtx hWfRecv src dst amt
  let evs := Events.record stRecv.events ctx.contractId
    [SacMetadata.symbolValue "transfer", (StellarAsset.Address.contract src).value,
      (StellarAsset.Address.contract dst).value, .string (SacMetadata.text .native).name]
    (StellarAsset.amountData amt none)
  have hTr := StellarAsset.transfer_effect ctx st stAuth stAuth stSpent stRecv
    (.contract src) (.contract dst) none amt evs hNonneg hAuth hExt hSpend hRecv hEv
  refine ⟨{ stRecv with events := evs }, hTr, hWfRecv.withEvents evs, rfl, rfl, hWf.noSigned, rfl, ?_⟩
  intro slot hSlotNe
  have hNe1 : slot ≠ ⟨tok, .persistent, SacContractBalance.key dst⟩ := fun h => hSlotNe (by rw [h])
  have hNe2 : slot ≠ ⟨tok, .persistent, SacContractBalance.key src⟩ := fun h => hSlotNe (by rw [h])
  simp [stRecv, stSpent, Storage.updateSlot, hNe1, hNe2]

theorem sacTransfer_wellFormed_ok {env : EnvState} {tok : Auth.ContractId}
    {parties : List Auth.ContractId} {ttl : UInt32} {bals : Auth.ContractId → Int}
    {src dst : Auth.ContractId} {amt : Int} {auth' : SourceAccountAuth.State}
    (hCtx : PermissiveCtx env.ctx tok ttl)
    (hWf : WellFormedSacToken tok parties ttl env.state bals)
    (hSrc : src ∈ parties) (hDst : dst ∈ parties) (hNe : src ≠ dst)
    (hNonneg : 0 ≤ amt) (hLe : amt ≤ bals src)
    (hFitsSrc : SacContractBalance.Fits (bals src - amt))
    (hFitsDst : SacContractBalance.Fits (bals dst + amt))
    (hAuth : StellarAsset.authorize env.state (.contract src) (some env.ctx) = .ok { env.state with auth := auth' }) :
    ∃ next,
      HostBridge.sacTransfer env (.contract src) (.contract dst) amt = ok next ∧
      next.ctx = env.ctx ∧
      WellFormedSacToken tok parties ttl next.state (updateBal bals src dst amt) ∧
      next.state.auth = auth' ∧
      next.state.contractTtl = env.state.contractTtl ∧
      next.state.signedAuthorization = none ∧
      next.state.events = Events.record env.state.events env.ctx.contractId
        [SacMetadata.symbolValue "transfer", (StellarAsset.Address.contract src).value,
          (StellarAsset.Address.contract dst).value, .string (SacMetadata.text .native).name]
        (StellarAsset.amountData amt none) ∧
      (∀ slot, slot.contract ≠ tok → next.state.store slot = env.state.store slot) := by
  obtain ⟨st', hTr, hWf', hA, hT, hS, hE, hO⟩ :=
    stellarTransfer_wellFormed_ok hCtx hWf hSrc hDst hNe hNonneg hLe hFitsSrc hFitsDst hAuth
  exact ⟨{ env with state := st' }, by simp [HostBridge.sacTransfer, HostBridge.liftHost, hTr, Except.map],
    rfl, hWf', hA, hT, hS, hE, hO⟩

/-! ## 4. Concrete `authorize` & `LedgerState.call` Steppers -/

theorem authorizeContract_direct_invoker (auth : SourceAccountAuth.State) (caller : Auth.ContractId)
    {cur inv : Auth.Invocation RuntimeVal} {rest : List (Auth.Invocation RuntimeVal)}
    (hFrames : auth.frames = cur :: inv :: rest)
    (hCall : inv.isContractCall = true) (hWho : inv.contract = caller) :
    SourceAccountAuth.authorizeContract auth caller .current = .ok auth := by
  cases auth with
  | mk src fr tr itr =>
    simp only at hFrames; subst hFrames
    simp [SourceAccountAuth.authorizeContract, InvokerAuth.tryAuthorize, hCall, hWho]

theorem requireAuth_direct_invoker (env : EnvState) (caller : Auth.ContractId)
    {cur inv : Auth.Invocation RuntimeVal} {rest : List (Auth.Invocation RuntimeVal)}
    (hNoSigned : env.state.signedAuthorization = none)
    (hFrames : env.state.auth.frames = cur :: inv :: rest)
    (hCall : inv.isContractCall = true) (hWho : inv.contract = caller) :
    HostBridge.requireAuth env (.contract caller) = ok env := by
  have hAC := authorizeContract_direct_invoker env.state.auth caller hFrames hCall hWho
  have hStep : LedgerState.authorizeAddress env.ctx env.state (.contract caller) .current = .ok env.state := by
    unfold LedgerState.authorizeAddress
    rw [hNoSigned]; dsimp only
    rw [hAC]; simp only [Except.mapError, Except.map]
    cases hS : env.state; simp only [hS] at hNoSigned; simp [hNoSigned]
  simp [HostBridge.requireAuth, HostBridge.liftHost, StellarAsset.Address.toStrKey, hStep, Except.map]

theorem authorize_direct_invoker (st : LedgerState.State) (caller : Auth.ContractId)
    (ctx : LedgerState.Context)
    {cur inv : Auth.Invocation RuntimeVal} {rest : List (Auth.Invocation RuntimeVal)}
    (hNoSigned : st.signedAuthorization = none)
    (hFrames : st.auth.frames = cur :: inv :: rest)
    (hCall : inv.isContractCall = true) (hWho : inv.contract = caller) :
    StellarAsset.authorize st (.contract caller) (some ctx) = .ok st := by
  have hAC := authorizeContract_direct_invoker st.auth caller hFrames hCall hWho
  unfold StellarAsset.authorize LedgerState.authorizeAddressOpt
  simp only [StellarAsset.Address.toStrKey, hNoSigned]
  rw [hAC]; simp only [Except.mapError, Except.map]
  cases hS : st; simp only [hS] at hNoSigned; simp [hNoSigned]

theorem consumeFirst_append_of_skip {pre : InvokerAuth.TrackerSet}
    {cur : Option Auth.ContractId} {who : Auth.ContractId} {args : Auth.Args RuntimeVal}
    {tail nextTail : InvokerAuth.TrackerSet}
    (hSkip : ∀ t ∈ pre, t.grantor ≠ who)
    (hTail : InvokerAuth.consumeFirst cur who args tail = some nextTail) :
    InvokerAuth.consumeFirst cur who args (pre ++ tail) = some (pre ++ nextTail) := by
  induction pre with
  | nil => exact hTail
  | cons hd tl ih =>
    have hHd : hd.tryMatch cur who args = none := by
      simp [InvokerAuth.Tracker.tryMatch, hSkip hd List.mem_cons_self]
    have hTl := ih (fun t ht => hSkip t (List.mem_cons_of_mem hd ht))
    show Auth.consumeFirst (·.tryMatch cur who args) (hd :: (tl ++ tail)) = some (hd :: (tl ++ nextTail))
    unfold Auth.consumeFirst
    rw [hHd]; dsimp only
    change Option.map (List.cons hd) (InvokerAuth.consumeFirst cur who args (tl ++ tail)) = some (hd :: (tl ++ nextTail))
    rw [hTl]; rfl

theorem authorize_grant_suffix (st : LedgerState.State) (grantor : Auth.ContractId)
    (ctx : LedgerState.Context)
    {cur inv : Auth.Invocation RuntimeVal} {rest : List (Auth.Invocation RuntimeVal)}
    {pre : InvokerAuth.TrackerSet} {tracker : InvokerAuth.Tracker} {parents : List (Auth.Frame RuntimeVal)}
    (hNoSigned : st.signedAuthorization = none)
    (hFrames : st.auth.frames = cur :: inv :: rest)
    (hIndirect : inv.contract ≠ grantor)
    (hCurCall : cur.isContractCall = true) (hCurNe : cur.contract ≠ grantor)
    (hList : st.auth.invokerTrackers = pre ++ [tracker])
    (hSkip : ∀ t ∈ pre, t.grantor ≠ grantor)
    (hGrantor : tracker.grantor = grantor)
    (hConsumed : tracker.invocation.consumed = [])
    (hRoot : tracker.invocation.root.invocation = cur)
    (hTFrames : tracker.invocation.frames = ⟨cur, none⟩ :: parents)
    (hParents : Auth.nearestMatched parents = none) :
    let nextInv : Auth.Tracker RuntimeVal :=
      { tracker.invocation with
        consumed := [[]]
        frames := ⟨cur, some []⟩ :: parents }
    StellarAsset.authorize st (.contract grantor) (some ctx) =
      .ok { st with auth := { st.auth with invokerTrackers := pre ++ [{ tracker with invocation := nextInv }] } } := by
  intro nextInv
  have hNotDirect : (inv.isContractCall && inv.contract == grantor) = false := by simp [hIndirect]
  have hCurFrame : cur.contractFrame? = some cur.contract := by
    simp [Auth.Invocation.contractFrame?, hCurCall]
  have hExt : tracker.invocation.extendMatch true .current = some ([], nextInv) := by
    simp [Auth.Tracker.extendMatch, hTFrames, hParents, hConsumed, Auth.select,
      Auth.Invocation.withArgs, hRoot, nextInv]
  have hMatch : tracker.tryMatch cur.contractFrame? grantor .current =
      some ([], { tracker with invocation := nextInv }) := by
    simp [InvokerAuth.Tracker.tryMatch, hCurFrame, hGrantor, hCurNe, hExt]
  have hSingle : InvokerAuth.consumeFirst cur.contractFrame? grantor .current [tracker] =
      some [{ tracker with invocation := nextInv }] := by
    simp [InvokerAuth.consumeFirst, Auth.consumeFirst, hMatch]
  have hConsume := consumeFirst_append_of_skip hSkip hSingle
  simp [StellarAsset.authorize, LedgerState.authorizeAddressOpt, hNoSigned,
    SourceAccountAuth.authorizeContract, InvokerAuth.tryAuthorize,
    hFrames, hNotDirect, hList, hConsume,
    Except.mapError, Except.map, StellarAsset.Address.toStrKey]

/-- Concrete stepper for `HostBridge.requireAuth env (.account owner)` consuming a single
matching root tracker on `env.state.auth` (after `pushFrame cur`). -/
theorem requireAuth_source_consume_root (env : EnvState) (owner : SourceAccountAuth.Account)
    (cur : Auth.Invocation RuntimeVal) (rest : List (Auth.Invocation RuntimeVal))
    (grant : Auth.Tree RuntimeVal)
    (hNoSigned : env.state.signedAuthorization = none)
    (hSource : env.state.auth.source = owner)
    (hFrames : env.state.auth.frames = cur :: rest)
    (hTrackers : env.state.auth.trackers = [{ root := grant, frames := [{ invocation := cur, matched := none }] }])
    (hRootInv : grant.invocation = cur) :
    let auth' : SourceAccountAuth.State :=
      { env.state.auth with
        trackers := [{ root := grant, consumed := [[]], frames := [{ invocation := cur, matched := some [] }] }] }
    HostBridge.requireAuth env (.account owner) = ok { env with state := { env.state with auth := auth' } } := by
  intro auth'
  have hAuthRun : SourceAccountAuth.authorize env.state.auth owner .current = .ok auth' := by
    rcases hA : env.state.auth with ⟨src, fr, tr, itr⟩
    simp only [hA] at hSource hFrames hTrackers
    subst hSource hFrames hTrackers
    simp [auth', hA, SourceAccountAuth.authorize, SourceAccountAuth.consumeFirst,
      SourceAccountAuth.allowNewRoot, SourceAccountAuth.blocksNewRoot,
      Auth.consumeFirst, Auth.Tracker.extendMatch, Auth.select, Auth.nearestMatched,
      Auth.Invocation.withArgs, hRootInv]
  have hStep : LedgerState.authorizeAddress env.ctx env.state (.account owner) .current =
      .ok { env.state with auth := auth' } := by
    unfold LedgerState.authorizeAddress
    rw [hNoSigned]; dsimp only
    rw [hAuthRun]; simp only [Except.mapError, Except.map]
    cases hS : env.state; simp only [hS] at hNoSigned; simp [hNoSigned]
  simp [HostBridge.requireAuth, HostBridge.liftHost, StellarAsset.Address.toStrKey, hStep, Except.map]

theorem ledgerCall_ok {st childSt : LedgerState.State} {callee : Auth.ContractId}
    {func : String} {args : List RuntimeVal} {res : RuntimeVal}
    {body : ExceptT HostError (StateM LedgerState.State) RuntimeVal}
    (hReentry : LedgerState.reentryDistance st.activeFrames callee = none)
    (hRun : body.run (LedgerState.pushAuthFrame ⟨callee, func, args⟩ st) = (.ok res, childSt)) :
    LedgerState.call .prohibited callee func args body st =
      (.ok res, LedgerState.popAuthFrame childSt) := by
  have hCheck : LedgerState.checkReentry .prohibited st.activeFrames callee = .ok () := by
    simp [LedgerState.checkReentry, hReentry]
  unfold LedgerState.call
  rw [hCheck]
  simp only [ExceptT.run] at hRun
  simp [ExceptT.run, hRun]

theorem afterFailedChild_eq_self (auth : SourceAccountAuth.State)
    (hExp : InvokerAuth.expire auth.invokerTrackers = auth.invokerTrackers) :
    auth.afterFailedChild = auth := by
  cases auth; simp [SourceAccountAuth.State.afterFailedChild] at hExp ⊢; exact hExp

/-! ## 5. Concrete `nestedSacTransfer` & `sacTransferOn` Steppers -/

theorem nestedSacTransfer_direct_ok {ctx : LedgerState.Context} {tok : Auth.ContractId}
    {parties : List Auth.ContractId} {ttl : UInt32} {st : LedgerState.State}
    {bals : Auth.ContractId → Int} (src dst : Auth.ContractId) (amt : Int)
    {inv : Auth.Invocation RuntimeVal} {rest : List (Auth.Invocation RuntimeVal)}
    (hCtx : PermissiveCtx (withContractCtx ctx tok) tok ttl)
    (hWf : WellFormedSacToken tok parties ttl st bals)
    (hReentry : LedgerState.reentryDistance st.auth.frames tok = none)
    (hFrames : st.auth.frames = inv :: rest)
    (hInvCall : inv.isContractCall = true) (hInvSrc : inv.contract = src)
    (hTrackers : InvokerAuth.expire st.auth.invokerTrackers = st.auth.invokerTrackers)
    (hSrc : src ∈ parties) (hDst : dst ∈ parties) (hNe : src ≠ dst)
    (hNonneg : 0 ≤ amt) (hLe : amt ≤ bals src)
    (hFitsSrc : SacContractBalance.Fits (bals src - amt))
    (hFitsDst : SacContractBalance.Fits (bals dst + amt)) :
    ∃ st',
      (nestedSacTransfer ctx tok (.contract src) (.contract dst) amt).run st = (.ok (), st') ∧
      WellFormedSacToken tok parties ttl st' (updateBal bals src dst amt) ∧
      st'.auth = st.auth ∧
      st'.contractTtl = st.contractTtl ∧
      st'.signedAuthorization = none ∧
      (∀ slot, slot.contract ≠ tok → st'.store slot = st.store slot) := by
  let tokenCtx := withContractCtx ctx tok
  let curInv : Auth.Invocation RuntimeVal :=
    ⟨tok, "transfer", [.contractAddress src, .contractAddress dst, StellarAsset.intValue amt]⟩
  let entered := LedgerState.pushAuthFrame curInv st
  have hNoSignedE : entered.signedAuthorization = none := by
    simp [entered, LedgerState.pushAuthFrame, hWf.noSigned]
  have hWfE : WellFormedSacToken tok parties ttl entered bals :=
    ⟨hNoSignedE, hWf.ttlLive, hWf.noRef, hWf.noRefTtl, hWf.hasAsset, hWf.hasMeta, hWf.hasBal⟩
  have hEnteredFrames : entered.auth.frames = curInv :: inv :: rest := by
    simp [entered, LedgerState.pushAuthFrame, SourceAccountAuth.State.pushFrame, hFrames]
  have hAuthE := authorize_direct_invoker entered src tokenCtx hNoSignedE hEnteredFrames hInvCall hInvSrc
  obtain ⟨st1, hTr, hWf1, hAuth1, hTtl1, hNoS1, _, hOther1⟩ :=
    stellarTransfer_wellFormed_ok hCtx hWfE hSrc hDst hNe hNonneg hLe hFitsSrc hFitsDst hAuthE
  have hBody : (LedgerState.liftExcept fun s =>
      (StellarAsset.transfer tokenCtx s (.contract src) (.contract dst) none amt).map
        (RuntimeVal.void, ·)).run entered = (.ok .void, st1) := by
    dsimp only [LedgerState.liftExcept, ExceptT.run]
    rw [hTr]; rfl
  have hActiveReentry : LedgerState.reentryDistance st.activeFrames tok = none := by
    simpa [LedgerState.State.activeFrames, hWf.noSigned] using hReentry
  have hCall := ledgerCall_ok hActiveReentry hBody
  have hPopAuth : (LedgerState.popAuthFrame st1).auth = st.auth := by
    change st1.auth.popFrame = st.auth
    rw [hAuth1, SourceAccountAuth.pop_pushed_frame_expires_pending_grants]
    exact afterFailedChild_eq_self st.auth hTrackers
  have hPopNoS : (LedgerState.popAuthFrame st1).signedAuthorization = none := by
    simp [LedgerState.popAuthFrame, hNoS1]
  refine ⟨LedgerState.popAuthFrame st1, ?_, ?_, hPopAuth, hTtl1, hPopNoS, hOther1⟩
  · unfold nestedSacTransfer
    simp only [ExceptT.run, StellarAsset.Address.value]
    change (match (LedgerState.call .prohibited tok "transfer"
        [.contractAddress src, .contractAddress dst, StellarAsset.intValue amt] _ st).1 with
      | Except.ok _ => (Except.ok (), _) | Except.error e => (Except.error e, _)) =
        (Except.ok (), LedgerState.popAuthFrame st1)
    rw [hCall]
  · exact ⟨hPopNoS, hWf1.ttlLive, hWf1.noRef, hWf1.noRefTtl, hWf1.hasAsset, hWf1.hasMeta, hWf1.hasBal⟩

theorem nestedSacTransfer_grant_ok {ctx : LedgerState.Context} {tok : Auth.ContractId}
    {parties : List Auth.ContractId} {ttl : UInt32} {st : LedgerState.State}
    {bals : Auth.ContractId → Int} (src dst : Auth.ContractId) (amt : Int)
    {inv : Auth.Invocation RuntimeVal} {rest : List (Auth.Invocation RuntimeVal)}
    {pre : InvokerAuth.TrackerSet} {parents : List (Auth.Frame RuntimeVal)}
    (hCtx : PermissiveCtx (withContractCtx ctx tok) tok ttl)
    (hWf : WellFormedSacToken tok parties ttl st bals)
    (hReentry : LedgerState.reentryDistance st.auth.frames tok = none)
    (hFrames : st.auth.frames = inv :: rest)
    (hIndirect : inv.contract ≠ src) (hTokNeSrc : tok ≠ src)
    (hGrantRoot : Auth.Tree RuntimeVal)
    (hGrantInv : hGrantRoot = .node ⟨tok, "transfer", [.contractAddress src, .contractAddress dst, StellarAsset.intValue amt]⟩ [])
    (hTrackers : st.auth.invokerTrackers =
      pre ++ [⟨src, { root := hGrantRoot, consumed := [], frames := parents }⟩])
    (hSkip : ∀ t ∈ pre, t.grantor ≠ src)
    (hParents : Auth.nearestMatched parents = none)
    (hSrc : src ∈ parties) (hDst : dst ∈ parties) (hNe : src ≠ dst)
    (hNonneg : 0 ≤ amt) (hLe : amt ≤ bals src)
    (hFitsSrc : SacContractBalance.Fits (bals src - amt))
    (hFitsDst : SacContractBalance.Fits (bals dst + amt)) :
    let finalTrackers :=
      InvokerAuth.expire (pre ++ [⟨src, { root := hGrantRoot, consumed := [[]], frames := parents }⟩])
    ∃ st',
      (nestedSacTransfer ctx tok (.contract src) (.contract dst) amt).run st = (.ok (), st') ∧
      WellFormedSacToken tok parties ttl st' (updateBal bals src dst amt) ∧
      st'.auth = { st.auth with invokerTrackers := finalTrackers } ∧
      st'.contractTtl = st.contractTtl ∧
      st'.signedAuthorization = none ∧
      (∀ slot, slot.contract ≠ tok → st'.store slot = st.store slot) := by
  intro finalTrackers
  let tokenCtx := withContractCtx ctx tok
  let curInv : Auth.Invocation RuntimeVal :=
    ⟨tok, "transfer", [.contractAddress src, .contractAddress dst, StellarAsset.intValue amt]⟩
  let entered := LedgerState.pushAuthFrame curInv st
  have hNoSignedE : entered.signedAuthorization = none := by
    simp [entered, LedgerState.pushAuthFrame, hWf.noSigned]
  have hWfE : WellFormedSacToken tok parties ttl entered bals :=
    ⟨hNoSignedE, hWf.ttlLive, hWf.noRef, hWf.noRefTtl, hWf.hasAsset, hWf.hasMeta, hWf.hasBal⟩
  have hCurCall : curInv.isContractCall = true := by
    simp [curInv, Auth.Invocation.isContractCall, Auth.creationFrameMarker]
  have hEnteredFrames : entered.auth.frames = curInv :: inv :: rest := by
    simp [entered, LedgerState.pushAuthFrame, SourceAccountAuth.State.pushFrame, hFrames]
  have hEnteredTrackers : entered.auth.invokerTrackers =
      (pre.map (·.push curInv)) ++
      [⟨src, { root := hGrantRoot, consumed := [], frames := ⟨curInv, none⟩ :: parents }⟩] := by
    simp [entered, LedgerState.pushAuthFrame, SourceAccountAuth.State.pushFrame,
      InvokerAuth.pushTrackers, InvokerAuth.Tracker.push, Auth.Tracker.push, hTrackers, curInv]
  have hSkipE : ∀ t ∈ pre.map (·.push curInv), t.grantor ≠ src := by
    intro t ht; obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht; exact hSkip t0 ht0
  have hRootEq : hGrantRoot.invocation = curInv := by subst hGrantInv; rfl
  have hAuthE := authorize_grant_suffix entered src tokenCtx hNoSignedE
    hEnteredFrames hIndirect hCurCall hTokNeSrc hEnteredTrackers hSkipE rfl rfl hRootEq rfl hParents
  obtain ⟨st1, hTr, hWf1, hAuth1, hTtl1, hNoS1, _, hOther1⟩ :=
    stellarTransfer_wellFormed_ok hCtx hWfE hSrc hDst hNe hNonneg hLe hFitsSrc hFitsDst hAuthE
  have hBody : (LedgerState.liftExcept fun s =>
      (StellarAsset.transfer tokenCtx s (.contract src) (.contract dst) none amt).map
        (RuntimeVal.void, ·)).run entered = (.ok .void, st1) := by
    dsimp only [LedgerState.liftExcept, ExceptT.run]
    rw [hTr]; rfl
  have hActiveReentry : LedgerState.reentryDistance st.activeFrames tok = none := by
    simpa [LedgerState.State.activeFrames, hWf.noSigned] using hReentry
  have hCall := ledgerCall_ok hActiveReentry hBody
  have hPopAuth : (LedgerState.popAuthFrame st1).auth = { st.auth with invokerTrackers := finalTrackers } := by
    change st1.auth.popFrame = { st.auth with invokerTrackers := finalTrackers }
    rw [hAuth1]
    cases hA : st.auth with
    | mk s fr tr itr =>
      simp only [entered, LedgerState.pushAuthFrame, SourceAccountAuth.State.pushFrame,
        SourceAccountAuth.State.popFrame, List.map_map, Function.comp_def, List.drop_succ_cons, List.drop_zero,
        Auth.Tracker.pop_push, List.map_id', InvokerAuth.popTrackers, List.map_append,
        List.map_cons, List.map_nil, InvokerAuth.Tracker.pop_push, finalTrackers, hA]
      simp [InvokerAuth.Tracker.pop, Auth.Tracker.pop]
  have hPopNoS : (LedgerState.popAuthFrame st1).signedAuthorization = none := by
    simp [LedgerState.popAuthFrame, hNoS1]
  refine ⟨LedgerState.popAuthFrame st1, ?_, ?_, hPopAuth, hTtl1, hPopNoS, hOther1⟩
  · unfold nestedSacTransfer
    simp only [ExceptT.run, StellarAsset.Address.value]
    change (match (LedgerState.call .prohibited tok "transfer"
        [.contractAddress src, .contractAddress dst, StellarAsset.intValue amt] _ st).1 with
      | Except.ok _ => (Except.ok (), _) | Except.error e => (Except.error e, _)) =
        (Except.ok (), LedgerState.popAuthFrame st1)
    rw [hCall]
  · exact ⟨hPopNoS, hWf1.ttlLive, hWf1.noRef, hWf1.noRefTtl, hWf1.hasAsset, hWf1.hasMeta, hWf1.hasBal⟩

theorem sacTransferOn_direct_ok {env : EnvState} {tok : Auth.ContractId}
    {parties : List Auth.ContractId} {ttl : UInt32}
    {bals : Auth.ContractId → Int} (src dst : Auth.ContractId) (amt : Int)
    {inv : Auth.Invocation RuntimeVal} {rest : List (Auth.Invocation RuntimeVal)}
    (hCtx : PermissiveCtx (withContractCtx env.ctx tok) tok ttl)
    (hWf : WellFormedSacToken tok parties ttl env.state bals)
    (hReentry : LedgerState.reentryDistance env.state.auth.frames tok = none)
    (hFrames : env.state.auth.frames = inv :: rest)
    (hInvCall : inv.isContractCall = true) (hInvSrc : inv.contract = src)
    (hTrackers : InvokerAuth.expire env.state.auth.invokerTrackers = env.state.auth.invokerTrackers)
    (hSrc : src ∈ parties) (hDst : dst ∈ parties) (hNe : src ≠ dst)
    (hNonneg : 0 ≤ amt) (hLe : amt ≤ bals src)
    (hFitsSrc : SacContractBalance.Fits (bals src - amt))
    (hFitsDst : SacContractBalance.Fits (bals dst + amt)) :
    ∃ next,
      sacTransferOn env tok (.contract src) (.contract dst) amt = ok next ∧
      next.ctx = env.ctx ∧
      WellFormedSacToken tok parties ttl next.state (updateBal bals src dst amt) ∧
      next.state.auth = env.state.auth ∧
      next.state.contractTtl = env.state.contractTtl ∧
      next.state.signedAuthorization = none ∧
      (∀ slot, slot.contract ≠ tok → next.state.store slot = env.state.store slot) := by
  let tokenCtx := withContractCtx env.ctx tok
  let curInv : Auth.Invocation RuntimeVal :=
    ⟨tok, "transfer", [.contractAddress src, .contractAddress dst, StellarAsset.intValue amt]⟩
  let entered := LedgerState.pushAuthFrame curInv env.state
  have hNoSignedE : entered.signedAuthorization = none := by
    simp [entered, LedgerState.pushAuthFrame, hWf.noSigned]
  have hWfE : WellFormedSacToken tok parties ttl entered bals :=
    ⟨hNoSignedE, hWf.ttlLive, hWf.noRef, hWf.noRefTtl, hWf.hasAsset, hWf.hasMeta, hWf.hasBal⟩
  have hEnteredFrames : entered.auth.frames = curInv :: inv :: rest := by
    simp [entered, LedgerState.pushAuthFrame, SourceAccountAuth.State.pushFrame, hFrames]
  have hAuthE := authorize_direct_invoker entered src tokenCtx hNoSignedE hEnteredFrames hInvCall hInvSrc
  obtain ⟨st1, hTr, hWf1, hAuth1, hTtl1, hNoS1, _, hOther1⟩ :=
    stellarTransfer_wellFormed_ok hCtx hWfE hSrc hDst hNe hNonneg hLe hFitsSrc hFitsDst hAuthE
  have hBody : (LedgerState.liftExcept fun s =>
      (StellarAsset.transfer tokenCtx s (.contract src) (.contract dst) none amt).map
        (RuntimeVal.void, ·)).run entered = (.ok .void, st1) := by
    dsimp only [LedgerState.liftExcept, ExceptT.run]
    rw [hTr]; rfl
  have hActiveReentry : LedgerState.reentryDistance env.state.activeFrames tok = none := by
    simpa [LedgerState.State.activeFrames, hWf.noSigned] using hReentry
  have hCall := ledgerCall_ok hActiveReentry hBody
  have hPopAuth : (LedgerState.popAuthFrame st1).auth = env.state.auth := by
    change st1.auth.popFrame = env.state.auth
    rw [hAuth1, SourceAccountAuth.pop_pushed_frame_expires_pending_grants]
    exact afterFailedChild_eq_self env.state.auth hTrackers
  have hPopNoS : (LedgerState.popAuthFrame st1).signedAuthorization = none := by
    simp [LedgerState.popAuthFrame, hNoS1]
  refine ⟨{ env with state := LedgerState.popAuthFrame st1 }, ?_, rfl,
    ⟨hPopNoS, hWf1.ttlLive, hWf1.noRef, hWf1.noRefTtl, hWf1.hasAsset, hWf1.hasMeta, hWf1.hasBal⟩,
    hPopAuth, hTtl1, hPopNoS, hOther1⟩
  unfold sacTransferOn HostBridge.invokeContract HostBridge.liftHost
  simp only [StellarAsset.Address.value]
  rw [hCall]; simp only [Except.map, bind_ok]

theorem sacTransferOn_grant_ok {env : EnvState} {tok : Auth.ContractId}
    {parties : List Auth.ContractId} {ttl : UInt32}
    {bals : Auth.ContractId → Int} (src dst : Auth.ContractId) (amt : Int)
    {inv : Auth.Invocation RuntimeVal} {rest : List (Auth.Invocation RuntimeVal)}
    {parents : List (Auth.Frame RuntimeVal)}
    (hCtx : PermissiveCtx (withContractCtx env.ctx tok) tok ttl)
    (hWf : WellFormedSacToken tok parties ttl env.state bals)
    (hReentry : LedgerState.reentryDistance env.state.auth.frames tok = none)
    (hFrames : env.state.auth.frames = inv :: rest)
    (hIndirect : inv.contract ≠ src) (hTokNeSrc : tok ≠ src)
    (hGrantRoot : Auth.Tree RuntimeVal)
    (hGrantInv : hGrantRoot = .node ⟨tok, "transfer", [.contractAddress src, .contractAddress dst, StellarAsset.intValue amt]⟩ [])
    (hTrackers : env.state.auth.invokerTrackers =
      [⟨src, { root := hGrantRoot, consumed := [], frames := parents }⟩])
    (hParents : Auth.nearestMatched parents = none)
    (hSrc : src ∈ parties) (hDst : dst ∈ parties) (hNe : src ≠ dst)
    (hNonneg : 0 ≤ amt) (hLe : amt ≤ bals src)
    (hFitsSrc : SacContractBalance.Fits (bals src - amt))
    (hFitsDst : SacContractBalance.Fits (bals dst + amt)) :
    let finalTrackers :=
      InvokerAuth.expire [⟨src, { root := hGrantRoot, consumed := [[]], frames := parents }⟩]
    ∃ next,
      sacTransferOn env tok (.contract src) (.contract dst) amt = ok next ∧
      next.ctx = env.ctx ∧
      WellFormedSacToken tok parties ttl next.state (updateBal bals src dst amt) ∧
      next.state.auth = { env.state.auth with invokerTrackers := finalTrackers } ∧
      next.state.contractTtl = env.state.contractTtl ∧
      next.state.signedAuthorization = none ∧
      (∀ slot, slot.contract ≠ tok → next.state.store slot = env.state.store slot) := by
  intro finalTrackers
  let tokenCtx := withContractCtx env.ctx tok
  let curInv : Auth.Invocation RuntimeVal :=
    ⟨tok, "transfer", [.contractAddress src, .contractAddress dst, StellarAsset.intValue amt]⟩
  let entered := LedgerState.pushAuthFrame curInv env.state
  have hNoSignedE : entered.signedAuthorization = none := by
    simp [entered, LedgerState.pushAuthFrame, hWf.noSigned]
  have hWfE : WellFormedSacToken tok parties ttl entered bals :=
    ⟨hNoSignedE, hWf.ttlLive, hWf.noRef, hWf.noRefTtl, hWf.hasAsset, hWf.hasMeta, hWf.hasBal⟩
  have hCurCall : curInv.isContractCall = true := by
    simp [curInv, Auth.Invocation.isContractCall, Auth.creationFrameMarker]
  have hEnteredFrames : entered.auth.frames = curInv :: inv :: rest := by
    simp [entered, LedgerState.pushAuthFrame, SourceAccountAuth.State.pushFrame, hFrames]
  have hEnteredTrackers : entered.auth.invokerTrackers =
      [] ++ [⟨src, { root := hGrantRoot, consumed := [], frames := ⟨curInv, none⟩ :: parents }⟩] := by
    simp [entered, LedgerState.pushAuthFrame, SourceAccountAuth.State.pushFrame,
      InvokerAuth.pushTrackers, InvokerAuth.Tracker.push, Auth.Tracker.push, hTrackers, curInv]
  have hRootEq : hGrantRoot.invocation = curInv := by subst hGrantInv; rfl
  have hAuthE := authorize_grant_suffix entered src tokenCtx hNoSignedE
    hEnteredFrames hIndirect hCurCall hTokNeSrc hEnteredTrackers (by simp) rfl rfl hRootEq rfl hParents
  obtain ⟨st1, hTr, hWf1, hAuth1, hTtl1, hNoS1, _, hOther1⟩ :=
    stellarTransfer_wellFormed_ok hCtx hWfE hSrc hDst hNe hNonneg hLe hFitsSrc hFitsDst hAuthE
  have hBody : (LedgerState.liftExcept fun s =>
      (StellarAsset.transfer tokenCtx s (.contract src) (.contract dst) none amt).map
        (RuntimeVal.void, ·)).run entered = (.ok .void, st1) := by
    dsimp only [LedgerState.liftExcept, ExceptT.run]
    rw [hTr]; rfl
  have hActiveReentry : LedgerState.reentryDistance env.state.activeFrames tok = none := by
    simpa [LedgerState.State.activeFrames, hWf.noSigned] using hReentry
  have hCall := ledgerCall_ok hActiveReentry hBody
  have hPopAuth : (LedgerState.popAuthFrame st1).auth =
      { env.state.auth with invokerTrackers := finalTrackers } := by
    change st1.auth.popFrame = { env.state.auth with invokerTrackers := finalTrackers }
    rw [hAuth1]
    cases hA : env.state.auth with
    | mk s fr tr itr =>
      simp only [entered, LedgerState.pushAuthFrame, SourceAccountAuth.State.pushFrame,
        SourceAccountAuth.State.popFrame, List.map_map, Function.comp_def, List.drop_succ_cons, List.drop_zero,
        Auth.Tracker.pop_push, List.map_id', InvokerAuth.popTrackers, List.nil_append,
        List.map_cons, List.map_nil, finalTrackers, hA]
      simp [InvokerAuth.Tracker.pop, Auth.Tracker.pop]
  have hPopNoS : (LedgerState.popAuthFrame st1).signedAuthorization = none := by
    simp [LedgerState.popAuthFrame, hNoS1]
  refine ⟨{ env with state := LedgerState.popAuthFrame st1 }, ?_, rfl,
    ⟨hPopNoS, hWf1.ttlLive, hWf1.noRef, hWf1.noRefTtl, hWf1.hasAsset, hWf1.hasMeta, hWf1.hasBal⟩,
    hPopAuth, hTtl1, hPopNoS, hOther1⟩
  unfold sacTransferOn HostBridge.invokeContract HostBridge.liftHost
  simp only [StellarAsset.Address.value]
  rw [hCall]; simp only [Except.map, bind_ok]

/-! ## 6. Concrete `approve`, `allowance`, & `transferFrom` Steppers -/

theorem sacAllowance_readEntry_at {sctx : LedgerState.StorageContext} {tok owner spender : Auth.ContractId}
    {store : LedgerState.Store} {v : SacAllowance.AllowanceValue} {entryTtl : Option UInt32}
    (hCid : sctx.currentContract = tok)
    (hPerm : ∀ slot, sctx.footprint slot = some .readWrite)
    (hFits : SacContractBalance.Fits v.amount)
    (hSlot : store ⟨tok, .temporary, SacAllowance.key (.contractAddress owner) (.contractAddress spender)⟩ =
      some ⟨SacAllowance.encode v, entryTtl⟩) :
    SacAllowance.readEntry sctx store (.contractAddress owner) (.contractAddress spender) =
      .ok (some v) := by
  have hEnf : Storage.enforce sctx
      ⟨tok, .temporary, SacAllowance.key (.contractAddress owner) (.contractAddress spender)⟩ .readOnly = .ok () := by
    simp [Storage.enforce, Storage.Access.permits, hPerm]
  unfold SacAllowance.readEntry SacContractBalance.readLedgerSlot
  have hSlotEq : sctx.slot .temporary
      (SacAllowance.key (.contractAddress owner) (.contractAddress spender)) =
      ⟨tok, .temporary, SacAllowance.key (.contractAddress owner) (.contractAddress spender)⟩ := by
    simp [Storage.Context.slot, hCid]
  simp only [hSlotEq, hEnf, Storage.valueAt, hSlot, Option.map_some, Except.mapError,
    Bind.bind, Except.bind, Pure.pure, Except.pure, Option.mapM, Functor.map, Except.map,
    SacAllowance.decode_encode v hFits]

theorem sacAllowance_read_at {sctx : LedgerState.StorageContext} {time : Storage.LedgerTime}
    {tok owner spender : Auth.ContractId} {store : LedgerState.Store}
    {v : SacAllowance.AllowanceValue} {entryTtl : Option UInt32}
    (hCid : sctx.currentContract = tok)
    (hPerm : ∀ slot, sctx.footprint slot = some .readWrite)
    (hFits : SacContractBalance.Fits v.amount)
    (hLive : time.sequence ≤ v.liveUntil)
    (hSlot : store ⟨tok, .temporary, SacAllowance.key (.contractAddress owner) (.contractAddress spender)⟩ =
      some ⟨SacAllowance.encode v, entryTtl⟩) :
    SacAllowance.read sctx time store (.contractAddress owner) (.contractAddress spender) = .ok v.amount :=
  SacAllowance.read_live sctx time store (.contractAddress owner) (.contractAddress spender) v
    (sacAllowance_readEntry_at hCid hPerm hFits hSlot) hLive

theorem sacAllowance_write_same_deadline_ok {sctx : LedgerState.StorageContext}
    {time : Storage.LedgerTime} {tok owner spender : Auth.ContractId}
    {store : LedgerState.Store} {oldAmt newAmt : Int} {liveUntil : UInt32}
    (hCid : sctx.currentContract = tok)
    (hPerm : ∀ slot, sctx.footprint slot = some .readWrite)
    (hOldFits : SacContractBalance.Fits oldAmt) (hNewFits : SacContractBalance.Fits newAmt)
    (hLive : time.sequence ≤ liveUntil) (hMax : liveUntil ≤ time.maxLiveUntil)
    (hSlot : store ⟨tok, .temporary, SacAllowance.key (.contractAddress owner) (.contractAddress spender)⟩ =
      some ⟨SacAllowance.encode ⟨oldAmt, liveUntil⟩, some liveUntil⟩) :
    SacAllowance.write sctx time store (.contractAddress owner) (.contractAddress spender)
        newAmt liveUntil =
      .ok (Storage.updateSlot store
        ⟨tok, .temporary, SacAllowance.key (.contractAddress owner) (.contractAddress spender)⟩
        (some ⟨SacAllowance.encode ⟨newAmt, liveUntil⟩, some liveUntil⟩)) := by
  have hNotBad : ¬(time.maxLiveUntil < liveUntil ∨ (0 < newAmt ∧ liveUntil < time.sequence)) := by
    intro hBad
    rcases hBad with hGt | ⟨_, hLt⟩
    · exact absurd hGt (UInt32.not_lt.mpr hMax)
    · exact absurd hLt (UInt32.not_lt.mpr hLive)
  have hRead := sacAllowance_readEntry_at hCid hPerm hOldFits hSlot
  have hNotSkip : ¬((some ⟨oldAmt, liveUntil⟩ : Option SacAllowance.AllowanceValue) = none ∧ newAmt ≤ 0) := by
    simp
  have hNoExt : ¬(0 < newAmt ∧ ((some ⟨oldAmt, liveUntil⟩ : Option SacAllowance.AllowanceValue).map (·.liveUntil)).getD 0 < liveUntil) := by
    simp [UInt32.lt_irrefl]
  have hSlotEq : sctx.slot .temporary
      (SacAllowance.key (.contractAddress owner) (.contractAddress spender)) =
      ⟨tok, .temporary, SacAllowance.key (.contractAddress owner) (.contractAddress spender)⟩ := by
    simp [Storage.Context.slot, hCid]
  have hEnf : Storage.enforce sctx
      (sctx.slot .temporary (SacAllowance.key (.contractAddress owner) (.contractAddress spender))) .readWrite =
      .ok () := by
    simp [Storage.enforce, Storage.Access.permits, hPerm]
  have hPut : Storage.putContractData sctx store .temporary
      (SacAllowance.key (.contractAddress owner) (.contractAddress spender))
      (SacAllowance.encode ⟨newAmt, liveUntil⟩) =
      .ok (Storage.updateSlot store
        ⟨tok, .temporary, SacAllowance.key (.contractAddress owner) (.contractAddress spender)⟩
        (some ⟨SacAllowance.encode ⟨newAmt, liveUntil⟩, some liveUntil⟩)) := by
    simp [Storage.putContractData, Storage.enforce, Storage.Access.permits, hPerm,
      hSlotEq, hSlot, Bind.bind, Except.bind, Pure.pure, Except.pure]
  unfold SacAllowance.write
  simp only [hNotBad, hRead, hNotSkip, hNewFits, hPut, hNoExt, ↓reduceIte,
    Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem sacAllowance_spend_same_deadline_ok {sctx : LedgerState.StorageContext}
    {time : Storage.LedgerTime} {tok owner spender : Auth.ContractId}
    {store : LedgerState.Store} {oldAmt amt : Int} {liveUntil : UInt32}
    (hCid : sctx.currentContract = tok)
    (hPerm : ∀ slot, sctx.footprint slot = some .readWrite)
    (hOldFits : SacContractBalance.Fits oldAmt)
    (hRemFits : SacContractBalance.Fits (oldAmt - amt))
    (hPos : 0 < amt) (hLe : amt ≤ oldAmt)
    (hLive : time.sequence ≤ liveUntil) (hMax : liveUntil ≤ time.maxLiveUntil)
    (hSlot : store ⟨tok, .temporary, SacAllowance.key (.contractAddress owner) (.contractAddress spender)⟩ =
      some ⟨SacAllowance.encode ⟨oldAmt, liveUntil⟩, some liveUntil⟩) :
    SacAllowance.spend sctx time store (.contractAddress owner) (.contractAddress spender) amt =
      .ok (Storage.updateSlot store
        ⟨tok, .temporary, SacAllowance.key (.contractAddress owner) (.contractAddress spender)⟩
        (some ⟨SacAllowance.encode ⟨oldAmt - amt, liveUntil⟩, some liveUntil⟩)) := by
  have hRead := sacAllowance_readEntry_at hCid hPerm hOldFits hSlot
  have hAvail : SacAllowance.available time (some ⟨oldAmt, liveUntil⟩) = oldAmt := by
    simp [SacAllowance.available, UInt32.not_lt.mpr hLive]
  have hNotLt : ¬ (oldAmt < amt) := Int.not_lt.mpr hLe
  have hW := sacAllowance_write_same_deadline_ok hCid hPerm hOldFits hRemFits hLive hMax hSlot
  unfold SacAllowance.spend
  simp only [hRead, hAvail, hNotLt, hPos, hRemFits, ↓reduceIte, Bind.bind, Except.bind]
  exact hW

theorem sacTransferFrom_wellFormed_ok {env : EnvState} {tok : Auth.ContractId}
    {parties : List Auth.ContractId} {ttl : UInt32} {bals : Auth.ContractId → Int}
    {spender owner dst : Auth.ContractId} {oldAllow amt : Int} {liveUntil : UInt32}
    {auth' : SourceAccountAuth.State}
    (hCtx : PermissiveCtx env.ctx tok ttl)
    (hWf : WellFormedSacToken tok parties ttl env.state bals)
    (hOwner : owner ∈ parties) (hDst : dst ∈ parties) (hNe : owner ≠ dst)
    (hPos : 0 < amt) (hLeAllow : amt ≤ oldAllow) (hLeBal : amt ≤ bals owner)
    (hOldAllowFits : SacContractBalance.Fits oldAllow)
    (hRemAllowFits : SacContractBalance.Fits (oldAllow - amt))
    (hFitsOwner : SacContractBalance.Fits (bals owner - amt))
    (hFitsDst : SacContractBalance.Fits (bals dst + amt))
    (hLive : env.ctx.time.sequence ≤ liveUntil) (hMax : liveUntil ≤ env.ctx.time.maxLiveUntil)
    (hAllowSlot : env.state.store ⟨tok, .temporary,
        SacAllowance.key (.contractAddress owner) (.contractAddress spender)⟩ =
      some ⟨SacAllowance.encode ⟨oldAllow, liveUntil⟩, some liveUntil⟩)
    (hAuth : StellarAsset.authorize env.state (.contract spender) (some env.ctx) =
      .ok { env.state with auth := auth' }) :
    let _storeAfterAllow := Storage.updateSlot env.state.store
      ⟨tok, .temporary, SacAllowance.key (.contractAddress owner) (.contractAddress spender)⟩
      (some ⟨SacAllowance.encode ⟨oldAllow - amt, liveUntil⟩, some liveUntil⟩)
    ∃ next,
      HostBridge.tokenTransferFrom env (.contract spender) (.contract owner) (.contract dst) amt = ok next ∧
      next.ctx = env.ctx ∧
      WellFormedSacToken tok parties ttl next.state (updateBal bals owner dst amt) ∧
      next.state.auth = auth' ∧
      next.state.contractTtl = env.state.contractTtl ∧
      next.state.signedAuthorization = none ∧
      next.state.store ⟨tok, .temporary,
        SacAllowance.key (.contractAddress owner) (.contractAddress spender)⟩ =
        some ⟨SacAllowance.encode ⟨oldAllow - amt, liveUntil⟩, some liveUntil⟩ ∧
      (∀ slot, slot.contract ≠ tok → next.state.store slot = env.state.store slot) := by
  intro storeAfterAllow
  let stAuth : LedgerState.State := { env.state with auth := auth' }
  have hWfAuth := hWf.withAuth auth'
  have hExt := sacExtend_wellFormed hCtx hWfAuth
  have hSpendAllow := sacAllowance_spend_same_deadline_ok hCtx.contractEq hCtx.storagePermits
    hOldAllowFits hRemAllowFits hPos hLeAllow hLive hMax hAllowSlot
  let stDelegated : LedgerState.State := { stAuth with store := storeAfterAllow }
  have hDelNonTemp : ∀ slot : Storage.Slot Auth.ContractId RuntimeVal,
      slot.durability ≠ .temporary → stDelegated.store slot = stAuth.store slot := by
    intro slot hNT
    have hNeSlot : slot ≠ ⟨tok, .temporary,
        SacAllowance.key (.contractAddress owner) (.contractAddress spender)⟩ :=
      fun hEq => hNT (hEq ▸ rfl)
    change storeAfterAllow slot = env.state.store slot
    simp [storeAfterAllow, Storage.updateSlot, hNeSlot]
  have hWfDelegated : WellFormedSacToken tok parties ttl stDelegated bals :=
    hWfAuth.of_nonTemp_store (st' := stDelegated)
      (by simp [stDelegated, stAuth, hWf.noSigned]) rfl hDelNonTemp
  let stSpent : LedgerState.State := { stDelegated with
    store := Storage.updateSlot storeAfterAllow
      ⟨tok, .persistent, SacContractBalance.key owner⟩
      (some ⟨SacContractBalance.encode ⟨bals owner - amt, true, false⟩, some ttl⟩) }
  have hSpend : StellarAsset.spend env.ctx stDelegated (.contract owner) amt = .ok stSpent :=
    sacSpend_wellFormed hCtx hWfDelegated hOwner hLeBal hFitsOwner
  have hWfSpent := hWfDelegated.updateSlot_bal owner hFitsOwner
  have hDstBalEq : (fun p => if p = owner then bals owner - amt else bals p) dst = bals dst := by
    simp [Ne.symm hNe]
  have hFitsDst' : SacContractBalance.Fits ((fun p => if p = owner then bals owner - amt else bals p) dst + amt) := by
    rwa [hDstBalEq]
  let stRecv : LedgerState.State := { stSpent with
    store := Storage.updateSlot stSpent.store
      ⟨tok, .persistent, SacContractBalance.key dst⟩
      (some ⟨SacContractBalance.encode ⟨(if dst = owner then bals owner - amt else bals dst) + amt, true, false⟩,
        some ttl⟩) }
  have hRecv : StellarAsset.receive env.ctx stSpent (.contract dst) amt = .ok stRecv :=
    sacReceive_wellFormed hCtx hWfSpent hDst hFitsDst'
  have hWfRecv0 := hWfSpent.updateSlot_bal dst hFitsDst'
  have hBalFunEq : (fun p => if p = dst then (if dst = owner then bals owner - amt else bals dst) + amt
      else if p = owner then bals owner - amt else bals p) = updateBal bals owner dst amt := by
    funext p; unfold updateBal
    by_cases hPo : p = owner
    · subst hPo; simp [hNe]
    · by_cases hPd : p = dst <;> simp [hPo, hPd, Ne.symm hNe]
  have hWfRecv : WellFormedSacToken tok parties ttl stRecv (updateBal bals owner dst amt) := by
    simpa [hBalFunEq] using hWfRecv0
  have hEv := transferEvent_wellFormed hCtx hWfRecv owner dst amt
  let evs := Events.record stRecv.events env.ctx.contractId
    [SacMetadata.symbolValue "transfer", (StellarAsset.Address.contract owner).value,
      (StellarAsset.Address.contract dst).value, .string (SacMetadata.text .native).name]
    (StellarAsset.amountData amt none)
  have hTf := StellarAsset.transfer_from_effect env.ctx env.state stAuth stAuth stSpent stRecv
    (.contract spender) (.contract owner) (.contract dst) amt storeAfterAllow evs
    (Int.le_of_lt hPos) hAuth hExt hSpendAllow hSpend hRecv hEv
  have hSlotAfter : stRecv.store ⟨tok, .temporary,
      SacAllowance.key (.contractAddress owner) (.contractAddress spender)⟩ =
      some ⟨SacAllowance.encode ⟨oldAllow - amt, liveUntil⟩, some liveUntil⟩ := by
    have hNe1 : (⟨tok, .temporary, SacAllowance.key (.contractAddress owner) (.contractAddress spender)⟩ :
        Storage.Slot Auth.ContractId RuntimeVal) ≠
        ⟨tok, .persistent, SacContractBalance.key dst⟩ := by intro h; cases h
    have hNe2 : (⟨tok, .temporary, SacAllowance.key (.contractAddress owner) (.contractAddress spender)⟩ :
        Storage.Slot Auth.ContractId RuntimeVal) ≠
        ⟨tok, .persistent, SacContractBalance.key owner⟩ := by intro h; cases h
    simp [stRecv, stSpent, storeAfterAllow, Storage.updateSlot, hNe1, hNe2]
  refine ⟨{ env with state := { stRecv with events := evs } },
    by simp [HostBridge.tokenTransferFrom, HostBridge.liftHost, hTf, Except.map],
    rfl, hWfRecv.withEvents evs, rfl, rfl, hWf.noSigned, hSlotAfter, ?_⟩
  intro slot hSlotNe
  have hNe1 : slot ≠ ⟨tok, .persistent, SacContractBalance.key dst⟩ := fun h => hSlotNe (by rw [h])
  have hNe2 : slot ≠ ⟨tok, .persistent, SacContractBalance.key owner⟩ := fun h => hSlotNe (by rw [h])
  have hNe3 : slot ≠ ⟨tok, .temporary,
      SacAllowance.key (.contractAddress owner) (.contractAddress spender)⟩ := fun h => hSlotNe (by rw [h])
  simp [stRecv, stSpent, storeAfterAllow, Storage.updateSlot, hNe1, hNe2, hNe3]

theorem nestedSacApprove_direct_ok {ctx : LedgerState.Context} {tok : Auth.ContractId}
    {parties : List Auth.ContractId} {ttl : UInt32} {st : LedgerState.State}
    {bals : Auth.ContractId → Int} (owner spender : Auth.ContractId) (oldAmt newAmt : Int)
    (liveUntil : UInt32)
    {inv : Auth.Invocation RuntimeVal} {rest : List (Auth.Invocation RuntimeVal)}
    (hCtx : PermissiveCtx (withContractCtx ctx tok) tok ttl)
    (hWf : WellFormedSacToken tok parties ttl st bals)
    (hReentry : LedgerState.reentryDistance st.auth.frames tok = none)
    (hFrames : st.auth.frames = inv :: rest)
    (hInvCall : inv.isContractCall = true) (hInvOwner : inv.contract = owner)
    (hTrackers : InvokerAuth.expire st.auth.invokerTrackers = st.auth.invokerTrackers)
    (hNonneg : 0 ≤ newAmt)
    (hOldFits : SacContractBalance.Fits oldAmt) (hNewFits : SacContractBalance.Fits newAmt)
    (hLive : ctx.time.sequence ≤ liveUntil) (hMax : liveUntil ≤ ctx.time.maxLiveUntil)
    (hSlot : st.store ⟨tok, .temporary,
        SacAllowance.key (.contractAddress owner) (.contractAddress spender)⟩ =
      some ⟨SacAllowance.encode ⟨oldAmt, liveUntil⟩, some liveUntil⟩) :
    let store' := Storage.updateSlot st.store
      ⟨tok, .temporary, SacAllowance.key (.contractAddress owner) (.contractAddress spender)⟩
      (some ⟨SacAllowance.encode ⟨newAmt, liveUntil⟩, some liveUntil⟩)
    ∃ st',
      (nestedSacApprove ctx tok (.contract owner) (.contract spender) newAmt liveUntil).run st = (.ok (), st') ∧
      st'.store = store' ∧
      WellFormedSacToken tok parties ttl st' bals ∧
      st'.auth = st.auth ∧
      st'.contractTtl = st.contractTtl ∧
      st'.signedAuthorization = none := by
  intro store'
  let tokenCtx := withContractCtx ctx tok
  let curInv : Auth.Invocation RuntimeVal :=
    ⟨tok, "approve", [.contractAddress owner, .contractAddress spender,
      StellarAsset.intValue newAmt, .u32 liveUntil.toBitVec]⟩
  let entered := LedgerState.pushAuthFrame curInv st
  have hNoSignedE : entered.signedAuthorization = none := by
    simp [entered, LedgerState.pushAuthFrame, hWf.noSigned]
  have hWfE : WellFormedSacToken tok parties ttl entered bals :=
    ⟨hNoSignedE, hWf.ttlLive, hWf.noRef, hWf.noRefTtl, hWf.hasAsset, hWf.hasMeta, hWf.hasBal⟩
  have hEnteredFrames : entered.auth.frames = curInv :: inv :: rest := by
    simp [entered, LedgerState.pushAuthFrame, SourceAccountAuth.State.pushFrame, hFrames]
  have hAuthE := authorize_direct_invoker entered owner tokenCtx hNoSignedE hEnteredFrames hInvCall hInvOwner
  have hExtE := sacExtend_wellFormed hCtx hWfE
  have hWrite := sacAllowance_write_same_deadline_ok (sctx := tokenCtx.storage) (time := tokenCtx.time)
    rfl hCtx.storagePermits hOldFits hNewFits hLive hMax hSlot
  have hNonTemp : ∀ slot : Storage.Slot Auth.ContractId RuntimeVal,
      slot.durability ≠ .temporary → store' slot = st.store slot := by
    intro slot hNT
    have hNe : slot ≠ ⟨tok, .temporary,
        SacAllowance.key (.contractAddress owner) (.contractAddress spender)⟩ := fun h => hNT (h ▸ rfl)
    simp [store', Storage.updateSlot, hNe]
  have hMeta : SacMetadata.metadata tokenCtx.storage store' = .ok (SacMetadata.text .native) := by
    have hHasMeta : store' ⟨tok, .instance, SacMetadata.metadataKey⟩ =
        some ⟨SacMetadata.encodeText (SacMetadata.text .native), none⟩ := by
      rw [hNonTemp _ (by simp)]; exact hWf.hasMeta
    have hRaw : SacMetadata.read tokenCtx.storage store' SacMetadata.metadataKey =
        .ok (SacMetadata.encodeText (SacMetadata.text .native)) := by
      simp [SacMetadata.read, Storage.getContractData, Storage.enforce, Storage.Access.permits,
        Storage.Context.slot, Storage.valueAt, tokenCtx, withContractCtx,
        hHasMeta, Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure]
    simp [SacMetadata.metadata, hRaw, SacMetadata.decode_encode_text, Except.bind]
  have hAppOk := StellarAsset.approve_effect tokenCtx entered entered entered
    (.contract owner) (.contract spender) newAmt liveUntil store' (SacMetadata.text .native)
    hNonneg hAuthE hExtE hWrite hMeta
  let childSt : LedgerState.State :=
    { entered with
      store := store'
      events := Events.record entered.events tokenCtx.contractId
        [SacMetadata.symbolValue "approve", .contractAddress owner, .contractAddress spender,
          .string (SacMetadata.text .native).name]
        (.vector [StellarAsset.intValue newAmt, .u32 liveUntil.toBitVec]) }
  have hBody : (LedgerState.liftExcept fun s =>
      (StellarAsset.approve tokenCtx s (.contract owner) (.contract spender) newAmt liveUntil).map
        (RuntimeVal.void, ·)).run entered = (.ok .void, childSt) := by
    dsimp only [LedgerState.liftExcept, ExceptT.run]
    rw [hAppOk]; rfl
  have hActiveReentry : LedgerState.reentryDistance st.activeFrames tok = none := by
    simpa [LedgerState.State.activeFrames, hWf.noSigned] using hReentry
  have hCall := ledgerCall_ok hActiveReentry hBody
  have hPopAuth : (LedgerState.popAuthFrame childSt).auth = st.auth := by
    change (st.auth.pushFrame curInv).popFrame = st.auth
    rw [SourceAccountAuth.pop_pushed_frame_expires_pending_grants]
    exact afterFailedChild_eq_self st.auth hTrackers
  have hPopNoS : (LedgerState.popAuthFrame childSt).signedAuthorization = none := by
    simp [LedgerState.popAuthFrame, childSt, hNoSignedE]
  have hPopStore : (LedgerState.popAuthFrame childSt).store = store' := rfl
  refine ⟨LedgerState.popAuthFrame childSt, ?_, hPopStore,
    hWf.of_nonTemp_store hPopNoS rfl (fun slot hNT => by rw [hPopStore]; exact hNonTemp slot hNT),
    hPopAuth, rfl, hPopNoS⟩
  unfold nestedSacApprove
  simp only [ExceptT.run, StellarAsset.Address.value]
  change (match (LedgerState.call .prohibited tok "approve"
      [.contractAddress owner, .contractAddress spender, StellarAsset.intValue newAmt,
        .u32 liveUntil.toBitVec] _ st).1 with
    | Except.ok _ => (Except.ok (), _) | Except.error e => (Except.error e, _)) =
      (Except.ok (), LedgerState.popAuthFrame childSt)
  rw [hCall]

theorem nestedSacAllowance_ok {ctx : LedgerState.Context} {tok : Auth.ContractId}
    {parties : List Auth.ContractId} {ttl : UInt32} {st : LedgerState.State}
    {bals : Auth.ContractId → Int} (owner spender : Auth.ContractId)
    {v : SacAllowance.AllowanceValue} {entryTtl : Option UInt32}
    (hCtx : PermissiveCtx (withContractCtx ctx tok) tok ttl)
    (hWf : WellFormedSacToken tok parties ttl st bals)
    (hReentry : LedgerState.reentryDistance st.auth.frames tok = none)
    (hTrackers : InvokerAuth.expire st.auth.invokerTrackers = st.auth.invokerTrackers)
    (hFits : SacContractBalance.Fits v.amount)
    (hLive : ctx.time.sequence ≤ v.liveUntil)
    (hSlot : st.store ⟨tok, .temporary,
        SacAllowance.key (.contractAddress owner) (.contractAddress spender)⟩ =
      some ⟨SacAllowance.encode v, entryTtl⟩) :
    ∃ st',
      (nestedSacAllowance ctx tok (.contract owner) (.contract spender)).run st = (.ok v.amount, st') ∧
      st'.store = st.store ∧
      WellFormedSacToken tok parties ttl st' bals ∧
      st'.auth = st.auth ∧
      st'.contractTtl = st.contractTtl ∧
      st'.signedAuthorization = none := by
  let tokenCtx := withContractCtx ctx tok
  let curInv : Auth.Invocation RuntimeVal :=
    ⟨tok, "allowance", [.contractAddress owner, .contractAddress spender]⟩
  let entered := LedgerState.pushAuthFrame curInv st
  have hNoSignedE : entered.signedAuthorization = none := by
    simp [entered, LedgerState.pushAuthFrame, hWf.noSigned]
  have hWfE : WellFormedSacToken tok parties ttl entered bals :=
    ⟨hNoSignedE, hWf.ttlLive, hWf.noRef, hWf.noRefTtl, hWf.hasAsset, hWf.hasMeta, hWf.hasBal⟩
  have hExtE := sacExtend_wellFormed hCtx hWfE
  have hRead := sacAllowance_read_at (sctx := tokenCtx.storage) (time := tokenCtx.time)
    rfl hCtx.storagePermits hFits hLive hSlot
  have hAllEff := StellarAsset.allowance_effect tokenCtx entered entered
    (.contract owner) (.contract spender) v.amount hExtE hRead
  have hBody : (LedgerState.liftExcept fun s =>
      (StellarAsset.allowance tokenCtx s (.contract owner) (.contract spender)).map fun (q, s') =>
        (StellarAsset.intValue q, s')).run entered = (.ok (StellarAsset.intValue v.amount), entered) := by
    simp [LedgerState.liftExcept, ExceptT.run, hAllEff, Except.map]
  have hActiveReentry : LedgerState.reentryDistance st.activeFrames tok = none := by
    simpa [LedgerState.State.activeFrames, hWf.noSigned] using hReentry
  have hCall := ledgerCall_ok hActiveReentry hBody
  have hAmt : StellarAsset.amount (StellarAsset.intValue v.amount) = .ok v.amount := by
    unfold StellarAsset.amount StellarAsset.intValue SacContractBalance.decodeSigned128
    simp only [Except.ok.injEq]
    exact BitVec.toInt_ofInt_eq_self (by decide) hFits.1 hFits.2
  have hPopAuth : (LedgerState.popAuthFrame entered).auth = st.auth := by
    change (st.auth.pushFrame curInv).popFrame = st.auth
    rw [SourceAccountAuth.pop_pushed_frame_expires_pending_grants]
    exact afterFailedChild_eq_self st.auth hTrackers
  have hPopNoS : (LedgerState.popAuthFrame entered).signedAuthorization = none := by
    simp [LedgerState.popAuthFrame, hNoSignedE]
  refine ⟨LedgerState.popAuthFrame entered, ?_, rfl,
    ⟨hPopNoS, hWf.ttlLive, hWf.noRef, hWf.noRefTtl, hWf.hasAsset, hWf.hasMeta, hWf.hasBal⟩,
    hPopAuth, rfl, hPopNoS⟩
  unfold nestedSacAllowance
  simp only [ExceptT.run, StellarAsset.Address.value]
  change (match (LedgerState.call .prohibited tok "allowance"
      [.contractAddress owner, .contractAddress spender] _ st).1 with
    | Except.ok val =>
      match StellarAsset.amount val with | Except.ok q => (Except.ok q, _) | Except.error e => (Except.error e, _)
    | Except.error e => (Except.error e, _)) = (Except.ok v.amount, LedgerState.popAuthFrame entered)
  rw [hCall]; dsimp only; rw [hAmt]

theorem nestedSacTransferFrom_direct_ok {ctx : LedgerState.Context} {tok : Auth.ContractId}
    {parties : List Auth.ContractId} {ttl : UInt32} {st : LedgerState.State}
    {bals : Auth.ContractId → Int} (spender owner dst : Auth.ContractId) (oldAllow amt : Int)
    (liveUntil : UInt32)
    {inv : Auth.Invocation RuntimeVal} {rest : List (Auth.Invocation RuntimeVal)}
    (hCtx : PermissiveCtx (withContractCtx ctx tok) tok ttl)
    (hWf : WellFormedSacToken tok parties ttl st bals)
    (hReentry : LedgerState.reentryDistance st.auth.frames tok = none)
    (hFrames : st.auth.frames = inv :: rest)
    (hInvCall : inv.isContractCall = true) (hInvSpender : inv.contract = spender)
    (hTrackers : InvokerAuth.expire st.auth.invokerTrackers = st.auth.invokerTrackers)
    (hOwner : owner ∈ parties) (hDst : dst ∈ parties) (hNe : owner ≠ dst)
    (hPos : 0 < amt) (hLeAllow : amt ≤ oldAllow) (hLeBal : amt ≤ bals owner)
    (hOldAllowFits : SacContractBalance.Fits oldAllow)
    (hRemAllowFits : SacContractBalance.Fits (oldAllow - amt))
    (hFitsOwner : SacContractBalance.Fits (bals owner - amt))
    (hFitsDst : SacContractBalance.Fits (bals dst + amt))
    (hLive : ctx.time.sequence ≤ liveUntil) (hMax : liveUntil ≤ ctx.time.maxLiveUntil)
    (hAllowSlot : st.store ⟨tok, .temporary,
        SacAllowance.key (.contractAddress owner) (.contractAddress spender)⟩ =
      some ⟨SacAllowance.encode ⟨oldAllow, liveUntil⟩, some liveUntil⟩) :
    ∃ st',
      (nestedSacTransferFrom ctx tok (.contract spender) (.contract owner) (.contract dst) amt).run st =
        (.ok (), st') ∧
      WellFormedSacToken tok parties ttl st' (updateBal bals owner dst amt) ∧
      st'.auth = st.auth ∧
      st'.contractTtl = st.contractTtl ∧
      st'.signedAuthorization = none ∧
      (∀ slot, slot.contract ≠ tok → st'.store slot = st.store slot) := by
  let tokenCtx := withContractCtx ctx tok
  let curInv : Auth.Invocation RuntimeVal :=
    ⟨tok, "transfer_from", [.contractAddress spender, .contractAddress owner,
      .contractAddress dst, StellarAsset.intValue amt]⟩
  let entered := LedgerState.pushAuthFrame curInv st
  have hNoSignedE : entered.signedAuthorization = none := by
    simp [entered, LedgerState.pushAuthFrame, hWf.noSigned]
  have hWfE : WellFormedSacToken tok parties ttl entered bals :=
    ⟨hNoSignedE, hWf.ttlLive, hWf.noRef, hWf.noRefTtl, hWf.hasAsset, hWf.hasMeta, hWf.hasBal⟩
  have hEnteredFrames : entered.auth.frames = curInv :: inv :: rest := by
    simp [entered, LedgerState.pushAuthFrame, SourceAccountAuth.State.pushFrame, hFrames]
  have hAuthE := authorize_direct_invoker entered spender tokenCtx hNoSignedE hEnteredFrames
    hInvCall hInvSpender
  let dummyEnv : EnvState := { ctx := tokenCtx, state := entered }
  have hAllowSlotE : dummyEnv.state.store ⟨tok, .temporary,
      SacAllowance.key (.contractAddress owner) (.contractAddress spender)⟩ =
      some ⟨SacAllowance.encode ⟨oldAllow, liveUntil⟩, some liveUntil⟩ := hAllowSlot
  obtain ⟨nextEnv, hTf, _, hWf', hAuth', hTtl', hNoS', _, hOther'⟩ :=
    sacTransferFrom_wellFormed_ok hCtx hWfE hOwner hDst hNe hPos hLeAllow hLeBal
      hOldAllowFits hRemAllowFits hFitsOwner hFitsDst hLive hMax hAllowSlotE hAuthE
  obtain ⟨childSt, hTfRaw, hNextEq⟩ := HostBridge.tokenTransferFrom_elim hTf
  have hBody : (LedgerState.liftExcept fun s =>
      (StellarAsset.transferFrom tokenCtx s (.contract spender) (.contract owner) (.contract dst) amt).map
        (RuntimeVal.void, ·)).run entered = (.ok .void, childSt) := by
    dsimp only [LedgerState.liftExcept, ExceptT.run]
    rw [hTfRaw]; rfl
  have hActiveReentry : LedgerState.reentryDistance st.activeFrames tok = none := by
    simpa [LedgerState.State.activeFrames, hWf.noSigned] using hReentry
  have hCall := ledgerCall_ok hActiveReentry hBody
  have hChEq : nextEnv.state = childSt := by rw [hNextEq]
  have hPopAuth : (LedgerState.popAuthFrame childSt).auth = st.auth := by
    change childSt.auth.popFrame = st.auth
    rw [← hChEq, hAuth', SourceAccountAuth.pop_pushed_frame_expires_pending_grants]
    exact afterFailedChild_eq_self st.auth hTrackers
  have hPopNoS : (LedgerState.popAuthFrame childSt).signedAuthorization = none := by
    simp [LedgerState.popAuthFrame, ← hChEq, hNoS']
  rw [hChEq] at hWf'
  refine ⟨LedgerState.popAuthFrame childSt, ?_, ?_, hPopAuth, ?_, hPopNoS, ?_⟩
  · unfold nestedSacTransferFrom
    simp only [ExceptT.run, StellarAsset.Address.value]
    change (match (LedgerState.call .prohibited tok "transfer_from"
        [.contractAddress spender, .contractAddress owner, .contractAddress dst,
          StellarAsset.intValue amt] _ st).1 with
      | Except.ok _ => (Except.ok (), _) | Except.error e => (Except.error e, _)) =
        (Except.ok (), LedgerState.popAuthFrame childSt)
    rw [hCall]
  · exact ⟨hPopNoS, hWf'.ttlLive, hWf'.noRef, hWf'.noRefTtl, hWf'.hasAsset, hWf'.hasMeta, hWf'.hasBal⟩
  · simp [LedgerState.popAuthFrame, ← hChEq, hTtl']; rfl
  · intro slot hSlotNe; rw [hChEq] at hOther'; exact hOther' slot hSlotNe

/-! ## 7. Concrete `storageSet`, `storageSetOn`, `nestedStorageSet`, & Composite Steppers -/

theorem storageSet_ok {Key Value DecodeError : Type}
    (env : EnvState) (durability : Storage.Durability)
    (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError)
    (key : Key) (value : Value)
    (hPerm : ∀ slot, env.ctx.storage.footprint slot = some .readWrite) :
    let slot := env.ctx.storage.slot durability (codec.encodeKey key)
    let liveUntil := match env.state.store slot with
      | some previous => previous.liveUntilLedger
      | none => env.ctx.storage.ttlForNewEntry durability
    let store' := Storage.updateSlot env.state.store slot (some ⟨codec.encodeValue value, liveUntil⟩)
    let next : EnvState := { env with state := { env.state with store := store' } }
    HostBridge.storageSet env durability codec key value = ok next ∧
    next.ctx = env.ctx ∧
    next.state.auth = env.state.auth ∧
    next.state.contractTtl = env.state.contractTtl ∧
    next.state.signedAuthorization = env.state.signedAuthorization ∧
    next.state.events = env.state.events ∧
    (∀ other, other ≠ slot → next.state.store other = env.state.store other) := by
  intro slot liveUntil store' next
  have hEnf : Storage.enforce env.ctx.storage slot .readWrite = .ok () := by
    simp [Storage.enforce, Storage.Access.permits, hPerm]
  have hPut : Storage.putContractData env.ctx.storage env.state.store durability
      (codec.encodeKey key) (codec.encodeValue value) = .ok store' := by
    unfold Storage.putContractData
    dsimp only
    rw [hEnf]
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, store', liveUntil, slot]
    congr
    cases env.state.store slot <;> rfl
  refine ⟨by simp [HostBridge.storageSet, HostBridge.liftStorageError, HostBridge.liftHost,
      Storage.set, hPut, Except.map, Except.mapError, next],
    rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro other hNe
  exact (Storage.put_contract_data_effect _ _ _ _ _ _ hPut).2.2 other hNe

theorem nestedStorageSet_ok {Key Value DecodeError : Type}
    (ctx : LedgerState.Context) (st : LedgerState.State) (contractId : Auth.ContractId)
    (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError)
    (key : Key) (value : Value)
    (hPerm : ∀ slot, ctx.storage.footprint slot = some .readWrite) :
    let slot : Storage.Slot Auth.ContractId RuntimeVal := ⟨contractId, .persistent, codec.encodeKey key⟩
    let liveUntil := match st.store slot with
      | some previous => previous.liveUntilLedger
      | none => (withContractCtx ctx contractId).storage.ttlForNewEntry .persistent
    let store' := Storage.updateSlot st.store slot (some ⟨codec.encodeValue value, liveUntil⟩)
    (nestedStorageSet ctx contractId codec key value).run st = (.ok (), { st with store := store' }) := by
  intro slot liveUntil store'
  have hEnf : Storage.enforce (withContractCtx ctx contractId).storage slot .readWrite = .ok () := by
    simp [Storage.enforce, Storage.Access.permits, withContractCtx, hPerm]
  have hSlotEq : (withContractCtx ctx contractId).storage.slot .persistent (codec.encodeKey key) = slot := rfl
  have hPut : Storage.putContractData (withContractCtx ctx contractId).storage st.store .persistent
      (codec.encodeKey key) (codec.encodeValue value) = .ok store' := by
    unfold Storage.putContractData
    simp only [hSlotEq, hEnf, Bind.bind, Except.bind, Pure.pure, Except.pure]
    dsimp only [store', liveUntil]
    cases st.store slot <;> rfl
  unfold nestedStorageSet
  simp only [ExceptT.run, Storage.set, hPut]

theorem storageSetOn_ok {Key Value DecodeError : Type}
    (env : EnvState) (contractId : Auth.ContractId)
    (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError)
    (key : Key) (value : Value)
    (hPerm : ∀ slot, env.ctx.storage.footprint slot = some .readWrite) :
    ∃ next,
      storageSetOn env contractId codec key value = ok next ∧
      next.ctx = env.ctx ∧
      next.state.auth = env.state.auth ∧
      next.state.contractTtl = env.state.contractTtl ∧
      next.state.signedAuthorization = env.state.signedAuthorization ∧
      (∀ slot, slot ≠ ⟨contractId, .persistent, codec.encodeKey key⟩ → next.state.store slot = env.state.store slot) := by
  let slot : Storage.Slot Auth.ContractId RuntimeVal := ⟨contractId, .persistent, codec.encodeKey key⟩
  let liveUntil := match env.state.store slot with
    | some previous => previous.liveUntilLedger
    | none => (withContractEnv env contractId).ctx.storage.ttlForNewEntry .persistent
  let store' := Storage.updateSlot env.state.store slot (some ⟨codec.encodeValue value, liveUntil⟩)
  have hBase := storageSet_ok (withContractEnv env contractId) .persistent codec key value hPerm
  refine ⟨{ env with state := { env.state with store := store' } }, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · unfold storageSetOn
    change (do let next ← HostBridge.storageSet (withContractEnv env contractId) .persistent codec key value
               ok { env with state := next.state }) = ok { env with state := { env.state with store := store' } }
    rw [hBase.1]
    simp only [bind_ok]
    rfl
  · intro other hNe
    exact hBase.2.2.2.2.2.2 other (by simpa [withContractEnv, withContractCtx, Storage.Context.slot, slot] using hNe)

theorem invokeWriteEmit_ok {Key Value DecodeError : Type}
    (env : EnvState) (calleeId : Auth.ContractId) (func : String) (args : List RuntimeVal)
    (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError)
    (key : Key) (value : Value) (topic : String) (evData : RuntimeVal)
    (hPerm : ∀ slot, env.ctx.storage.footprint slot = some .readWrite)
    (hNoSigned : env.state.signedAuthorization = none)
    (hReentry : LedgerState.reentryDistance env.state.auth.frames calleeId = none)
    (hTrackers : InvokerAuth.expire env.state.auth.invokerTrackers = env.state.auth.invokerTrackers)
    (hNotExec : ∀ ref, codec.encodeKey key ≠ RuntimeVal.executableTag ref) :
    ∃ next,
      invokeWriteEmit env calleeId func args codec key value topic evData = ok next ∧
      next.ctx = env.ctx ∧
      next.state.auth = env.state.auth ∧
      next.state.contractTtl = env.state.contractTtl ∧
      next.state.signedAuthorization = none ∧
      (∀ cid ref, env.state.store ⟨cid, .persistent, .executableTag ref⟩ = none →
        next.state.store ⟨cid, .persistent, .executableTag ref⟩ = none) ∧
      (∀ slot, slot.contract ≠ calleeId → next.state.store slot = env.state.store slot) := by
  let entered := LedgerState.pushAuthFrame ⟨calleeId, func, args⟩ env.state
  have hSet := nestedStorageSet_ok env.ctx entered calleeId codec key value hPerm
  set store1 := Storage.updateSlot entered.store ⟨calleeId, .persistent, codec.encodeKey key⟩
    (some ⟨codec.encodeValue value, match entered.store ⟨calleeId, .persistent, codec.encodeKey key⟩ with
      | some previous => previous.liveUntilLedger
      | none => (withContractCtx env.ctx calleeId).storage.ttlForNewEntry .persistent⟩)
  let s1 : LedgerState.State := { entered with store := store1 }
  let s2 : LedgerState.State := { s1 with
    events := Events.record s1.events calleeId [.symbol topic.toUTF8] evData }
  have hBody : (do
      nestedStorageSet env.ctx calleeId codec key value
      nestedEmitEvent calleeId [.symbol topic.toUTF8] evData
      pure RuntimeVal.void).run entered = (.ok .void, s2) := by
    simp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, StateT.bind,
      Pure.pure, ExceptT.pure]
    have hSet' : nestedStorageSet env.ctx calleeId codec key value entered = (.ok (), s1) := hSet
    rw [hSet']; rfl
  have hActiveReentry : LedgerState.reentryDistance env.state.activeFrames calleeId = none := by
    simpa [LedgerState.State.activeFrames, hNoSigned] using hReentry
  have hCall := ledgerCall_ok hActiveReentry hBody
  have hPopAuth : (LedgerState.popAuthFrame s2).auth = env.state.auth := by
    change (env.state.auth.pushFrame _).popFrame = env.state.auth
    rw [SourceAccountAuth.pop_pushed_frame_expires_pending_grants]
    exact afterFailedChild_eq_self env.state.auth hTrackers
  have hPopNoS : (LedgerState.popAuthFrame s2).signedAuthorization = none := by
    simp [LedgerState.popAuthFrame, s2, s1, entered, LedgerState.pushAuthFrame, hNoSigned]
  refine ⟨{ env with state := LedgerState.popAuthFrame s2 }, ?_, rfl, hPopAuth, rfl, hPopNoS, ?_, ?_⟩
  · unfold invokeWriteEmit HostBridge.invokeContract HostBridge.liftHost
    simp only [hCall, Except.map, bind_ok]
  · intro cid ref hNone
    have hNe : (⟨cid, .persistent, .executableTag ref⟩ :
        Storage.Slot Auth.ContractId RuntimeVal) ≠ ⟨calleeId, .persistent, codec.encodeKey key⟩ := by
      intro h; injection h with _ _ hK; exact hNotExec ref hK.symm
    simp [LedgerState.popAuthFrame, s2, s1, store1, entered, LedgerState.pushAuthFrame,
      Storage.updateSlot, hNe, hNone]
  · intro slot hSlotNe
    have hNe : slot ≠ ⟨calleeId, .persistent, codec.encodeKey key⟩ := fun h => hSlotNe (by rw [h])
    simp [LedgerState.popAuthFrame, s2, s1, store1, entered, LedgerState.pushAuthFrame,
      Storage.updateSlot, hNe]

theorem invokeTransferWriteEmit_direct_ok {Key Value DecodeError : Type}
    {tok : Auth.ContractId} {parties : List Auth.ContractId} {ttl : UInt32}
    {bals : Auth.ContractId → Int}
    (env : EnvState) (calleeId : Auth.ContractId) (func : String) (args : List RuntimeVal)
    (dst : Auth.ContractId) (amt : Int)
    (codec : Storage.Codec Key RuntimeVal Value RuntimeVal DecodeError)
    (key : Key) (value : Value) (topic : String) (evData : RuntimeVal)
    (hCtx : PermissiveCtx (withContractCtx env.ctx tok) tok ttl)
    (hWf : WellFormedSacToken tok parties ttl env.state bals)
    (hReentryCallee : LedgerState.reentryDistance env.state.auth.frames calleeId = none)
    (hReentryTok : LedgerState.reentryDistance (⟨calleeId, func, args⟩ :: env.state.auth.frames) tok = none)
    (hTokNeCallee : tok ≠ calleeId)
    (hFuncCall : (Auth.Invocation.mk calleeId func args).isContractCall = true)
    (hTrackers : InvokerAuth.expire env.state.auth.invokerTrackers = env.state.auth.invokerTrackers)
    (hTrackersPush : InvokerAuth.expire (InvokerAuth.pushTrackers env.state.auth.invokerTrackers ⟨calleeId, func, args⟩) =
      InvokerAuth.pushTrackers env.state.auth.invokerTrackers ⟨calleeId, func, args⟩)
    (hCalleeIn : calleeId ∈ parties) (hDstIn : dst ∈ parties) (hNe : calleeId ≠ dst)
    (hNonneg : 0 ≤ amt) (hLe : amt ≤ bals calleeId)
    (hFitsSrc : SacContractBalance.Fits (bals calleeId - amt))
    (hFitsDst : SacContractBalance.Fits (bals dst + amt))
    (hNotExec : ∀ ref, codec.encodeKey key ≠ RuntimeVal.executableTag ref) :
    ∃ next,
      invokeTransferWriteEmit env calleeId func args tok (.contract calleeId) (.contract dst) amt
        codec key value topic evData = ok next ∧
      next.ctx = env.ctx ∧
      WellFormedSacToken tok parties ttl next.state (updateBal bals calleeId dst amt) ∧
      next.state.auth = env.state.auth ∧
      next.state.contractTtl = env.state.contractTtl ∧
      next.state.signedAuthorization = none ∧
      (∀ slot, slot.contract ≠ tok → slot.contract ≠ calleeId → next.state.store slot = env.state.store slot) := by
  let entered := LedgerState.pushAuthFrame ⟨calleeId, func, args⟩ env.state
  have hNoSignedE : entered.signedAuthorization = none := by
    simp [entered, LedgerState.pushAuthFrame, hWf.noSigned]
  have hWfE : WellFormedSacToken tok parties ttl entered bals :=
    ⟨hNoSignedE, hWf.ttlLive, hWf.noRef, hWf.noRefTtl, hWf.hasAsset, hWf.hasMeta, hWf.hasBal⟩
  obtain ⟨s1, hTr, hWf1, hAuth1, hTtl1, hNoS1, hOther1⟩ :=
    nestedSacTransfer_direct_ok calleeId dst amt hCtx hWfE hReentryTok rfl hFuncCall rfl hTrackersPush
      hCalleeIn hDstIn hNe hNonneg hLe hFitsSrc hFitsDst
  have hSet := nestedStorageSet_ok env.ctx s1 calleeId codec key value hCtx.storagePermits
  set store2 := Storage.updateSlot s1.store ⟨calleeId, .persistent, codec.encodeKey key⟩
    (some ⟨codec.encodeValue value, match s1.store ⟨calleeId, .persistent, codec.encodeKey key⟩ with
      | some previous => previous.liveUntilLedger
      | none => (withContractCtx env.ctx calleeId).storage.ttlForNewEntry .persistent⟩)
  let s2 : LedgerState.State := { s1 with store := store2 }
  let s3 : LedgerState.State := { s2 with
    events := Events.record s2.events calleeId [.symbol topic.toUTF8] evData }
  have hBody : (do
      nestedSacTransfer env.ctx tok (.contract calleeId) (.contract dst) amt
      nestedStorageSet env.ctx calleeId codec key value
      nestedEmitEvent calleeId [.symbol topic.toUTF8] evData
      pure RuntimeVal.void).run entered = (.ok .void, s3) := by
    simp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.run, ExceptT.mk, StateT.bind,
      Pure.pure, ExceptT.pure]
    have hTr'' : nestedSacTransfer env.ctx tok (.contract calleeId) (.contract dst) amt entered = (.ok (), s1) := hTr
    have hSet'' : nestedStorageSet env.ctx calleeId codec key value s1 = (.ok (), s2) := hSet
    rw [hTr'']; dsimp only [StateT.bind, ExceptT.bindCont]; rw [hSet'']; rfl
  have hActiveReentry : LedgerState.reentryDistance env.state.activeFrames calleeId = none := by
    simpa [LedgerState.State.activeFrames, hWf.noSigned] using hReentryCallee
  have hCall := ledgerCall_ok hActiveReentry hBody
  have hPopAuth : (LedgerState.popAuthFrame s3).auth = env.state.auth := by
    change s3.auth.popFrame = env.state.auth
    have hS3A : s3.auth = entered.auth := hAuth1
    rw [hS3A]
    change (env.state.auth.pushFrame _).popFrame = env.state.auth
    rw [SourceAccountAuth.pop_pushed_frame_expires_pending_grants]
    exact afterFailedChild_eq_self env.state.auth hTrackers
  have hPopNoS : (LedgerState.popAuthFrame s3).signedAuthorization = none := by
    simp [LedgerState.popAuthFrame, s3, s2, hNoS1]
  have hNoRef2 : ∀ cid ref, (LedgerState.popAuthFrame s3).store ⟨cid, .persistent, .executableTag ref⟩ = none := by
    intro cid ref
    have hNe : (⟨cid, .persistent, .executableTag ref⟩ :
        Storage.Slot Auth.ContractId RuntimeVal) ≠ ⟨calleeId, .persistent, codec.encodeKey key⟩ := by
      intro h; injection h with _ _ hK; exact hNotExec ref hK.symm
    simp [LedgerState.popAuthFrame, s3, s2, store2, Storage.updateSlot, hNe, hWf1.noRef cid ref]
  have hWf' := hWf1.of_other_contract_store hPopNoS rfl hNoRef2 fun slot hSlotTok => by
    have hNe : slot ≠ ⟨calleeId, .persistent, codec.encodeKey key⟩ :=
      fun h => hTokNeCallee (by rw [← hSlotTok, h])
    simp [LedgerState.popAuthFrame, s3, s2, store2, Storage.updateSlot, hNe]
  refine ⟨{ env with state := LedgerState.popAuthFrame s3 }, ?_, rfl, hWf', hPopAuth, hTtl1, hPopNoS, ?_⟩
  · unfold invokeTransferWriteEmit HostBridge.invokeContract HostBridge.liftHost
    simp only [hCall, Except.map, bind_ok]
  · intro slot hNotTok hNotCallee
    have hNe2 : slot ≠ ⟨calleeId, .persistent, codec.encodeKey key⟩ := fun h => hNotCallee (by rw [h])
    simp only [LedgerState.popAuthFrame, s3, s2, store2, Storage.updateSlot, hNe2, ↓reduceIte]
    exact hOther1 slot hNotTok

/-! ## 8. Concrete WASM Executable Lookup Helper -/

theorem lookup_wasm_executable_ok (ttlCtx : ContractTtl.Context) (ttl : ContractTtl.State)
    (id : Auth.ContractId) (hash : ContractTtl.Hash) (entryTtl : Option UInt32)
    (hPerm : ∀ slot, ttlCtx.footprint slot = some .readWrite)
    (hSlot : ttl (ttlCtx.slot .persistent (.instance id)) = some ⟨.instance (.wasm hash), entryTtl⟩) :
    AddressExecutable.lookup (fun _ => .ok false) ttlCtx ttl (.contract id) = .ok (some (.wasm hash)) := by
  exact AddressExecutable.lookup_contract_executable (fun _ => .ok false) ttlCtx ttl id (.wasm hash)
    (by simp [Storage.enforce, Storage.Access.permits, hPerm])
    (by simp only [Storage.valueAt, ContractTtl.slot, Storage.Context.slot] at hSlot ⊢; rw [hSlot]; rfl)

end SorobanLeanAeneas.ConcreteWitness
