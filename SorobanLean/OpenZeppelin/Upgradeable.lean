import SorobanLean.Host.ContractTtl
import SorobanLean.Host.LedgerState
import SorobanLean.SDK.Events
import SorobanLean.SDK.Storage
import SorobanLean.ProofAudit

namespace SorobanLean.OpenZeppelin.Upgradeable

open SorobanLean.Host
open SorobanLean.SDK

/-!
Formal Soroban host/storage model of OpenZeppelin Stellar `0.8.0`
`stellar_contract_utils::upgradeable` (`UpgradeableStorageKey::SchemaVersion` in `.instance`
storage defaulting to `0 : UInt32`, one-way eager schema migration guard, and contract
executable WASM bytecode updates).
-/

/-- Upgrade and schema-migration errors. -/
inductive Error where
  | alreadyMigrated (currentVersion targetVersion : UInt32)
  | immutableStellarAsset
  | missingCodeEntry
  | host (err : HostError)
  deriving DecidableEq, Repr

namespace Error

def toHostError : Error → HostError
  | .alreadyMigrated _ _ => .hostError 0 1
  | .immutableStellarAsset => HostError.invalidAction
  | .missingCodeEntry => .hostError 3 3
  | .host err => err

def ofSdkStorageError : Storage.Error HostError → Error
  | .host e => .host (HostError.ofStorageError e)
  | .conversion e => .host e

end Error

/-- `#[contracttype] pub enum UpgradeableStorageKey { SchemaVersion }` RuntimeVal encoding. -/
def schemaVersionKey : RuntimeVal :=
  .vector [.symbol "SchemaVersion".toUTF8]

abbrev schemaVersionSlot (ctx : LedgerState.Context) :
    Storage.Slot Auth.ContractId RuntimeVal :=
  ctx.storage.slot .instance schemaVersionKey

def schemaVersionCodec : SDK.Storage.Codec Unit RuntimeVal UInt32 RuntimeVal HostError where
  encodeKey _ := schemaVersionKey
  encodeValue v := .u32 v.toBitVec
  decodeValue
    | .u32 bits => .ok (UInt32.ofBitVec bits)
    | _ => .error HostError.unexpectedType

theorem schemaVersionCodec_roundtrip (v : UInt32) :
    schemaVersionCodec.decodeValue (schemaVersionCodec.encodeValue v) = .ok v := by
  cases v; rfl

/-! ## Schema Versioning & Migration (`getSchemaVersion`, `setSchemaVersion`, `migrateToVersion`) -/

/-- Returns the current schema version stored in `.instance` storage, defaulting to `0`
(`e.storage().instance().get(&UpgradeableStorageKey::SchemaVersion).unwrap_or(0)`). -/
def getSchemaVersion (ctx : LedgerState.Context) (state : LedgerState.State) :
    Except Error UInt32 :=
  match (SDK.Storage.get ctx.storage state.store .instance schemaVersionCodec ()).mapError
      Error.ofSdkStorageError with
  | .ok (some version) => .ok version
  | .ok none => .ok 0
  | .error err => .error err

/-- Records `version` under `UpgradeableStorageKey::SchemaVersion` in `.instance` storage. -/
def setSchemaVersion (ctx : LedgerState.Context) (state : LedgerState.State)
    (version : UInt32) : Except Error LedgerState.State := do
  let store ← (SDK.Storage.set ctx.storage state.store .instance schemaVersionCodec () version).mapError
    (fun e => Error.host (HostError.ofStorageError e))
  return { state with store }

/-- Eager storage migration combinator (`Pattern 1` in `stellar_contract_utils::upgradeable`):
enforces `currentVersion < targetVersion`, runs `step`, and records `SchemaVersion := targetVersion`
to prevent replay. -/
def migrateToVersion {α : Type} (ctx : LedgerState.Context) (state : LedgerState.State)
    (targetVersion : UInt32)
    (step : LedgerState.State → Except Error (α × LedgerState.State)) :
    Except Error (α × LedgerState.State) := do
  let currentVersion ← getSchemaVersion ctx state
  if !(currentVersion < targetVersion) then
    throw (.alreadyMigrated currentVersion targetVersion)
  let (result, migrated) ← step state
  let recorded ← setSchemaVersion ctx migrated targetVersion
  return (result, recorded)

/-! ## Contract Executable WASM Update (`upgrade`, `authorizedUpgrade`) -/

/-- Updates the current contract's executable WASM hash in `state.contractTtl`
(`e.deployer().update_current_contract(ContractExecutable::Wasm(new_wasm_hash))`),
verifying that the contract instance exists, is not an immutable Stellar Asset Contract,
and that the target WASM code entry is uploaded on the ledger. -/
def upgrade (ctx : LedgerState.Context) (state : LedgerState.State)
    (newWasmHash : ContractTtl.Hash) : Except Error LedgerState.State := do
  let currentExec ← (ContractTtl.loadInstance ctx.ttlContext state.contractTtl ctx.contractId).mapError
    (fun e => Error.host (HostError.ofContractTtlError e))
  if currentExec == .stellarAsset then
    throw .immutableStellarAsset
  let codeExists ← (Storage.hasContractData ctx.ttlContext state.contractTtl .persistent
      (.code newWasmHash)).mapError (fun e => Error.host (HostError.ofStorageError e))
  if !codeExists then
    throw .missingCodeEntry
  let contractTtl ← (Storage.putContractData ctx.ttlContext state.contractTtl .persistent
      (.instance ctx.contractId) (.instance (.wasm newWasmHash))).mapError
    (fun e => Error.host (HostError.ofStorageError e))
  return { state with contractTtl }

/-- Standard authorized upgrade entrypoint matching OpenZeppelin's `Upgradeable::upgrade`:
requires `operator` authorization via `LedgerState.authorizeAddress`, then updates the
current contract's executable WASM hash. -/
def authorizedUpgrade (ctx : LedgerState.Context) (state : LedgerState.State)
    (operator : StrKey.Address) (newWasmHash : ContractTtl.Hash)
    (args : Auth.Args RuntimeVal := .current)
    (authenticate : Option LedgerState.AccountAuth := none) :
    Except Error LedgerState.State := do
  let authed ← (LedgerState.authorizeAddress ctx state operator args authenticate).mapError .host
  upgrade ctx authed newWasmHash

/-! ## Schema Version, Anti-Replay Migration & Upgrade Security Theorems -/

theorem getSchemaVersion_default_zero (ctx : LedgerState.Context) (state : LedgerState.State)
    (absent : Storage.valueAt state.store (schemaVersionSlot ctx) = none) :
    getSchemaVersion ctx state = .ok 0 := by
  simp [getSchemaVersion, SDK.Storage.get_spec, schemaVersionCodec,
    Storage.enforce_instance, absent, Except.mapError]

theorem setSchemaVersion_roundtrip {ctx : LedgerState.Context} {state next : LedgerState.State}
    {version : UInt32} (ok : setSchemaVersion ctx state version = .ok next) :
    getSchemaVersion ctx next = .ok version := by
  unfold setSchemaVersion at ok
  obtain ⟨store, hset_err, hret⟩ := successfulBind ok
  have hset : SDK.Storage.set ctx.storage state.store .instance schemaVersionCodec () version = .ok store :=
    mapError_eq_ok hset_err
  simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret
  subst next
  have hget := SDK.Storage.get_after_set ctx.storage state.store store .instance
    schemaVersionCodec () version hset (schemaVersionCodec_roundtrip version)
  simp [getSchemaVersion, hget, Except.mapError]

theorem setSchemaVersion_ok (ctx : LedgerState.Context) (state : LedgerState.State)
    (version : UInt32) :
    ∃ next, setSchemaVersion ctx state version = .ok next ∧
      getSchemaVersion ctx next = .ok version := by
  let ttl := (state.store (schemaVersionSlot ctx)).elim
    (ctx.storage.ttlForNewEntry .instance) Storage.Entry.liveUntilLedger
  let store := Storage.updateSlot state.store (schemaVersionSlot ctx)
    (some ⟨.u32 version.toBitVec, ttl⟩)
  have hset : SDK.Storage.set ctx.storage state.store .instance schemaVersionCodec () version = .ok store := by
    rw [SDK.Storage.set_spec, Storage.put_contract_data_spec]
    simp [schemaVersionCodec, Storage.enforce_instance, store, ttl]
  let next : LedgerState.State := { state with store }
  have hok : setSchemaVersion ctx state version = .ok next := by
    simp [setSchemaVersion, hset, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure, next]
  exact ⟨next, hok, setSchemaVersion_roundtrip hok⟩

theorem setSchemaVersion_preserves_other_slots {ctx : LedgerState.Context}
    {state next : LedgerState.State} {version : UInt32}
    (ok : setSchemaVersion ctx state version = .ok next) :
    next.auth = state.auth ∧
      next.contractTtl = state.contractTtl ∧
      next.events = state.events ∧
      next.classic = state.classic ∧
      (∀ other, other ≠ schemaVersionSlot ctx → next.store other = state.store other) := by
  unfold setSchemaVersion at ok
  obtain ⟨store, hset_err, hret⟩ := successfulBind ok
  have hset : SDK.Storage.set ctx.storage state.store .instance schemaVersionCodec () version = .ok store :=
    mapError_eq_ok hset_err
  simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret
  subst next
  have heff := (Storage.put_contract_data_effect ctx.storage state.store store .instance
    schemaVersionKey (.u32 version.toBitVec) hset).2.2
  exact ⟨rfl, rfl, rfl, rfl, heff⟩

theorem migrateToVersion_sets_schemaVersion {α : Type}
    {ctx : LedgerState.Context} {state next : LedgerState.State}
    {targetVersion : UInt32} {result : α}
    {step : LedgerState.State → Except Error (α × LedgerState.State)}
    (ok : migrateToVersion ctx state targetVersion step = .ok (result, next)) :
    (∃ prior, getSchemaVersion ctx state = .ok prior ∧ prior < targetVersion) ∧
      getSchemaVersion ctx next = .ok targetVersion := by
  unfold migrateToVersion at ok
  obtain ⟨currentVersion, hcur, ok⟩ := successfulBind ok
  by_cases hlt : currentVersion < targetVersion
  · rw [ite_eq_right (by simp [hlt] : ¬ ((!decide (currentVersion < targetVersion)) = true))] at ok
    obtain ⟨⟨res, migrated⟩, _, ok⟩ := successfulBind ok
    obtain ⟨recorded, hset, hret⟩ := successfulBind ok
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hret
    rcases hret with ⟨rfl, rfl⟩
    exact ⟨⟨currentVersion, hcur, hlt⟩, setSchemaVersion_roundtrip hset⟩
  · simp [hlt, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok

/-- Running `migrateToVersion` when `currentVersion ≥ targetVersion` (`targetVersion ≤ currentVersion`)
is rejected before executing `step`, producing zero state mutation. -/
theorem migrateToVersion_replay_rejected {α : Type}
    (ctx : LedgerState.Context) (state : LedgerState.State)
    (currentVersion targetVersion : UInt32)
    (step : LedgerState.State → Except Error (α × LedgerState.State))
    (hcur : getSchemaVersion ctx state = .ok currentVersion)
    (hge : targetVersion ≤ currentVersion) :
    migrateToVersion ctx state targetVersion step =
        .error (.alreadyMigrated currentVersion targetVersion) ∧
      LedgerState.runAtomic
        (fun s (tv : UInt32) => (migrateToVersion ctx s tv step).mapError Error.toHostError)
        state targetVersion = (.error (.hostError 0 1), state) := by
  have hnotlt : ¬ (currentVersion < targetVersion) := UInt32.not_lt.mpr hge
  have herr : migrateToVersion ctx state targetVersion step =
      .error (.alreadyMigrated currentVersion targetVersion) := by
    simp [migrateToVersion, hcur, hnotlt, Bind.bind, Except.bind,
      throw, throwThe, MonadExceptOf.throw]
  refine ⟨herr, ?_⟩
  apply LedgerState.runAtomic_error
  simp [herr, Except.mapError, Error.toHostError]

/-- Once `migrateToVersion` to `targetVersion` succeeds, any replay at `targetVersion`
(or any earlier version `≤ targetVersion`) fails without mutating state. -/
theorem migrateToVersion_then_replay_rejected {α β : Type}
    {ctx : LedgerState.Context} {state next : LedgerState.State}
    {targetVersion replayVersion : UInt32} {result : α}
    {step₁ : LedgerState.State → Except Error (α × LedgerState.State)}
    (step₂ : LedgerState.State → Except Error (β × LedgerState.State))
    (ok : migrateToVersion ctx state targetVersion step₁ = .ok (result, next))
    (hle : replayVersion ≤ targetVersion) :
    migrateToVersion ctx next replayVersion step₂ =
        .error (.alreadyMigrated targetVersion replayVersion) ∧
      LedgerState.runAtomic
        (fun s (tv : UInt32) => (migrateToVersion ctx s tv step₂).mapError Error.toHostError)
        next replayVersion = (.error (.hostError 0 1), next) :=
  migrateToVersion_replay_rejected ctx next targetVersion replayVersion step₂
    (migrateToVersion_sets_schemaVersion ok).2 hle

/-- Unauthorized `authorizedUpgrade` fails and rolls back all state atomically. -/
theorem authorizedUpgrade_unauthorized_rollback
    (ctx : LedgerState.Context) (state : LedgerState.State)
    (operator : StrKey.Address) (newWasmHash : ContractTtl.Hash)
    (args : Auth.Args RuntimeVal) (authenticate : Option LedgerState.AccountAuth)
    (err : HostError)
    (hAuth : LedgerState.authorizeAddress ctx state operator args authenticate = .error err) :
    authorizedUpgrade ctx state operator newWasmHash args authenticate = .error (.host err) ∧
      LedgerState.runAtomic
        (fun s (hash : ContractTtl.Hash) =>
          (authorizedUpgrade ctx s operator hash args authenticate).mapError Error.toHostError |>.map ((), ·))
        state newWasmHash = (.error err, state) := by
  have herr : authorizedUpgrade ctx state operator newWasmHash args authenticate =
      .error (.host err) := by
    simp [authorizedUpgrade, hAuth, Except.mapError, Bind.bind, Except.bind]
  refine ⟨herr, ?_⟩
  apply LedgerState.runAtomic_error
  simp [herr, Except.mapError, Except.map, Error.toHostError]

theorem authorizedUpgrade_wrong_source_rollback
    (ctx : LedgerState.Context) (state : LedgerState.State)
    (who : SourceAccountAuth.Account) (newWasmHash : ContractTtl.Hash)
    (args : Auth.Args RuntimeVal)
    (noSigned : state.signedAuthorization = none)
    (nonempty : state.auth.frames ≠ [])
    (wrong : who ≠ state.auth.source) :
    LedgerState.runAtomic
      (fun s (hash : ContractTtl.Hash) =>
        (authorizedUpgrade ctx s (.account who) hash args none).mapError Error.toHostError |>.map ((), ·))
      state newWasmHash = (.error (.hostError 9 6), state) :=
  (authorizedUpgrade_unauthorized_rollback ctx state (.account who) newWasmHash args none
    (.hostError 9 6)
    (LedgerState.authorizeAddress_source_wrong_account ctx state who args noSigned nonempty wrong)).2

private theorem authorizeAddress_preserves_contractTtl
    {ctx : LedgerState.Context} {state authed : LedgerState.State}
    {operator : StrKey.Address} {args : Auth.Args RuntimeVal}
    (hAuth : LedgerState.authorizeAddress ctx state operator args none = .ok authed) :
    authed.contractTtl = state.contractTtl := by
  unfold LedgerState.authorizeAddress at hAuth
  cases hSA : state.signedAuthorization with
  | none =>
    rw [hSA] at hAuth
    obtain ⟨_, _, rfl⟩ := map_eq_ok hAuth
    rfl
  | some sa =>
    rw [hSA] at hAuth
    cases hCtx : ctx.signedAuthorization with
    | none => rw [hCtx] at hAuth; contradiction
    | some saCtx =>
      simp only [hCtx, Option.getD, Bind.bind, Except.bind] at hAuth
      have hDefEff : ∀ {p c req}, LedgerState.defaultAccountAuth ctx p req = .ok c →
          c.effects = p.effects := by
        intro p c req hd
        cases hAddr : req.address with
        | contract _ =>
          simp [LedgerState.defaultAccountAuth, hAddr, throw, throwThe, MonadExceptOf.throw] at hd
        | account id =>
          simp only [LedgerState.defaultAccountAuth, hAddr, Bind.bind, Except.bind] at hd
          cases hChk : ClassicAccountAuth.check
              (ctx.classic.getD { sequence := ctx.time.sequence })
              p.effects.classic id req.payload req.signature with
          | error _ => simp [hChk] at hd
          | ok _ =>
            simp only [hChk, Pure.pure, Except.pure, Except.ok.injEq] at hd
            rw [← hd]
      have hStep : ∀ {initSa : SignedAuthorization.State LedgerState.AuthEffects},
          initSa.effects.contractTtl = state.contractTtl →
          (do
            let decision ← SignedAuthorization.authorizeBeforeNonce saCtx
              (LedgerState.defaultAccountAuth ctx) initSa operator args
            match decision with
            | .ready nextSa => return { state with
                store := nextSa.effects.store
                classic := nextSa.effects.classic
                delegatedAuth := nextSa.effects.delegatedAuth
                contractTtl := nextSa.effects.contractTtl
                events := nextSa.effects.events
                signedAuthorization := some (nextSa.withEffects ()) }
            | .consume nextSa index tracker key expiration =>
              let finishedSa ← SignedAuthorization.Decision.finish saCtx
                (.consume nextSa index tracker key expiration)
              let slot := LedgerState.nonceSlot key
              (Storage.enforce ctx.storage slot .readWrite).mapError HostError.ofStorageError
              if (finishedSa.effects.store slot).isSome then throw AuthNonce.existingNonce
              let store := Storage.updateSlot finishedSa.effects.store slot
                (some ⟨.void, some (max expiration ctx.storage.temporaryMinLiveUntil)⟩)
              return { state with
                store
                classic := finishedSa.effects.classic
                delegatedAuth := finishedSa.effects.delegatedAuth
                contractTtl := finishedSa.effects.contractTtl
                events := finishedSa.effects.events
                signedAuthorization := some (finishedSa.withEffects ()) }) = .ok authed →
          authed.contractTtl = state.contractTtl := by
        intro initSa hInit hDo
        cases hDec : SignedAuthorization.authorizeBeforeNonce saCtx
            (LedgerState.defaultAccountAuth ctx) initSa operator args with
        | error _ => simp [hDec, Bind.bind, Except.bind] at hDo
        | ok dec =>
          rw [hDec] at hDo
          cases dec with
          | ready nextSa =>
            simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at hDo
            rw [← hDo]
            have hFull : SignedAuthorization.authorize saCtx (LedgerState.defaultAccountAuth ctx)
                initSa operator args = .ok nextSa := by
              simp [SignedAuthorization.authorize, hDec, SignedAuthorization.Decision.finish,
                Bind.bind, Except.bind]
            have hPres := SignedAuthorization.authorize_preserves_effects hFull (fun _ _ _ => hDefEff)
            exact (congrArg LedgerState.AuthEffects.contractTtl hPres).trans hInit
          | consume nextSa idx trk key exp =>
            simp only [Bind.bind, Except.bind] at hDo
            cases hFin : SignedAuthorization.Decision.finish saCtx (.consume nextSa idx trk key exp) with
            | error _ => simp [hFin] at hDo
            | ok finSa =>
              rw [hFin] at hDo
              have hFull : SignedAuthorization.authorize saCtx (LedgerState.defaultAccountAuth ctx)
                  initSa operator args = .ok finSa := by
                simp [SignedAuthorization.authorize, hDec, hFin, Bind.bind, Except.bind]
              have hPres := SignedAuthorization.authorize_preserves_effects hFull (fun _ _ _ => hDefEff)
              simp only [Except.mapError] at hDo
              cases hEnf : Storage.enforce ctx.storage (LedgerState.nonceSlot key) .readWrite with
              | error _ => simp [hEnf] at hDo
              | ok _ =>
                simp only [hEnf] at hDo
                split at hDo
                · simp [throw, throwThe, MonadExceptOf.throw] at hDo
                · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hDo
                  rw [← hDo]
                  exact (congrArg LedgerState.AuthEffects.contractTtl hPres).trans hInit
      exact hStep rfl hAuth

/-- Successful `authorizedUpgrade` updates the contract's executable WASM hash while preserving
all other contract instances and all non-nonce contract storage entries (including `SchemaVersion`). -/
theorem authorizedUpgrade_updates_wasm_and_preserves_storage
    {ctx : LedgerState.Context} {state next : LedgerState.State}
    {operator : StrKey.Address} {newWasmHash : ContractTtl.Hash}
    {args : Auth.Args RuntimeVal}
    (ok : authorizedUpgrade ctx state operator newWasmHash args none = .ok next) :
    ContractTtl.loadInstance ctx.ttlContext next.contractTtl ctx.contractId =
        .ok (.wasm newWasmHash) ∧
      (∀ otherId, otherId ≠ ctx.contractId →
        next.contractTtl (ContractTtl.slot (.instance otherId)) =
          state.contractTtl (ContractTtl.slot (.instance otherId))) ∧
      (∀ slot, (∀ key, slot ≠ LedgerState.nonceSlot key) →
        next.store slot = state.store slot) ∧
      getSchemaVersion ctx next = getSchemaVersion ctx state := by
  unfold authorizedUpgrade at ok
  obtain ⟨authed, hAuth_err, hUpg⟩ := successfulBind ok
  have hAuth : LedgerState.authorizeAddress ctx state operator args none = .ok authed :=
    mapError_eq_ok hAuth_err
  have hAuthTtl : authed.contractTtl = state.contractTtl :=
    authorizeAddress_preserves_contractTtl hAuth
  unfold upgrade at hUpg
  obtain ⟨currentExec, _, hUpg⟩ := successfulBind hUpg
  by_cases hAsset : (currentExec == .stellarAsset) = true
  · simp [hAsset, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hUpg
  · simp only [hAsset, Bool.false_eq_true, ↓reduceIte] at hUpg
    obtain ⟨codeExists, _, hUpg⟩ := successfulBind hUpg
    cases codeExists with
    | false => simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hUpg
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hUpg
      obtain ⟨contractTtl, hPut_err, hRet⟩ := successfulBind hUpg
      have hPut : Storage.putContractData ctx.ttlContext authed.contractTtl .persistent
          (.instance ctx.contractId) (.instance (.wasm newWasmHash)) = .ok contractTtl :=
        mapError_eq_ok hPut_err
      simp only [Pure.pure, Except.pure, Except.ok.injEq] at hRet
      subst next
      have hWrite := Storage.write_access_of_put_contract_data_ok _ _ _ _ _ _ hPut
      have hRead := Storage.enforce_read_of_write ctx.ttlContext _ hWrite
      have hEff := Storage.put_contract_data_effect _ _ _ _ _ _ hPut
      simp only [ContractTtl.context_slot] at hRead hEff
      have hEntry : contractTtl (ContractTtl.slot (.instance ctx.contractId)) =
          some ⟨.instance (.wasm newWasmHash),
            (authed.contractTtl (ContractTtl.slot (.instance ctx.contractId))).elim
              (ctx.ttlContext.ttlForNewEntry .persistent) Storage.Entry.liveUntilLedger⟩ := by
        rw [Storage.put_contract_data_spec, ContractTtl.context_slot] at hPut
        have hWriteSlot : Storage.enforce ctx.ttlContext (ContractTtl.slot (.instance ctx.contractId))
            .readWrite = .ok () := by simpa [ContractTtl.context_slot] using hWrite
        simp only [hWriteSlot, Except.ok.injEq] at hPut
        rw [← hPut, Storage.update_slot_same]
      have hLoad := ContractTtl.load_instance_present ctx.ttlContext contractTtl ctx.contractId
        (.wasm newWasmHash) _ hRead hEntry
      have hNonNonce := LedgerState.authorizeAddress_preserves_non_nonce_slots hAuth
      have hSchemaSlot : authed.store (schemaVersionSlot ctx) = state.store (schemaVersionSlot ctx) :=
        hNonNonce (schemaVersionSlot ctx) (fun key hEq => by
          have := congrArg Storage.Slot.durability hEq
          cases this)
      refine ⟨hLoad, fun otherId hNe => ?_, hNonNonce, ?_⟩
      · dsimp only
        rw [hEff.2.2 (ContractTtl.slot (.instance otherId)) (by simp [ContractTtl.slot, hNe]), hAuthTtl]
      · simp [getSchemaVersion, SDK.Storage.get_spec, schemaVersionCodec, Storage.valueAt, hSchemaSlot]

/-! ## Concrete Non-Vacuity Witness -/

theorem upgradeable_lifecycle_nonvacuous :
    let contractId : Auth.ContractId := 33#256
    let oldWasm : ContractTtl.Hash := 44#256
    let newWasm : ContractTtl.Hash := 55#256
    let admin : BitVec 256 := 66#256
    let inv : Auth.Invocation RuntimeVal := ⟨contractId, "upgrade", []⟩
    let ttlState : ContractTtl.State := fun s =>
      if s = ContractTtl.slot (.instance contractId) then
        some ⟨.instance (.wasm oldWasm), some 500⟩
      else if s = ContractTtl.slot (.code newWasm) then
        some ⟨.wasmCode, some 500⟩
      else none
    let ctx : LedgerState.Context :=
      { storage := ⟨contractId, fun _ => some .readWrite, 100, 100⟩
        time := { sequence := 100, maxLiveUntil := 10000 }
        source := admin
        ttlContext := ⟨(), fun _ => some .readWrite, 100, 100⟩ }
    let s0 : LedgerState.State :=
      { store := fun _ => none
        auth := SourceAccountAuth.State.start admin inv [ .node inv [] ]
        contractTtl := ttlState
        events := #[] }
    getSchemaVersion ctx s0 = .ok 0 ∧
      ∃ s1 s2,
        authorizedUpgrade ctx s0 (.account admin) newWasm = .ok s1 ∧
        ContractTtl.loadInstance ctx.ttlContext s1.contractTtl contractId = .ok (.wasm newWasm) ∧
        migrateToVersion ctx s1 2 (fun s => .ok ((), s)) = .ok ((), s2) ∧
        getSchemaVersion ctx s2 = .ok 2 ∧
        migrateToVersion ctx s2 2 (fun s => .ok ((), s)) = .error (.alreadyMigrated 2 2) := by
  intro contractId oldWasm newWasm admin inv ttlState ctx s0
  have hv0 : getSchemaVersion ctx s0 = .ok 0 := getSchemaVersion_default_zero ctx s0 rfl
  refine ⟨hv0, ?_⟩
  let sAuthed : LedgerState.State :=
    { s0 with auth := ⟨admin, [inv], [⟨.node inv [], [[]], [⟨inv, some []⟩]⟩], []⟩ }
  have hAuth : LedgerState.authorizeAddress ctx s0 (.account admin) .current none = .ok sAuthed := by
    simp [LedgerState.authorizeAddress, s0, SourceAccountAuth.authorize_single_grant,
      Auth.Invocation.withArgs, Auth.Tree.invocation, Except.map, Except.mapError, sAuthed]
  let ttl1 := Storage.updateSlot ttlState (ContractTtl.slot (.instance contractId))
    (some ⟨.instance (.wasm newWasm), some 500⟩)
  let s1 : LedgerState.State := { sAuthed with contractTtl := ttl1 }
  have hUpg : authorizedUpgrade ctx s0 (.account admin) newWasm = .ok s1 := by
    have hLoad0 : ContractTtl.loadInstance ctx.ttlContext sAuthed.contractTtl contractId =
        .ok (.wasm oldWasm) := by
      apply ContractTtl.load_instance_present (deadline := some 500)
      · rfl
      · simp [sAuthed, s0, ttlState]
    have hHasCode : Storage.hasContractData ctx.ttlContext sAuthed.contractTtl .persistent
        (.code newWasm) = .ok true := by
      rw [Storage.has_contract_data_spec]
      have hNe : ContractTtl.slot (.code newWasm) ≠ ContractTtl.slot (.instance contractId) := by
        decide
      simp [ctx, sAuthed, s0, ttlState, Storage.enforce, Storage.Access.permits,
        Storage.valueAt, hNe, Except.map]
    have hPutCode : Storage.putContractData ctx.ttlContext sAuthed.contractTtl .persistent
        (.instance contractId) (.instance (.wasm newWasm)) = .ok ttl1 := by
      rw [Storage.put_contract_data_spec, ContractTtl.context_slot]
      simp [ctx, sAuthed, s0, ttlState, Storage.enforce, Storage.Access.permits, ttl1]
    have hCid : ctx.contractId = contractId := rfl
    simp [authorizedUpgrade, hAuth, upgrade, hCid, hLoad0, hHasCode, hPutCode,
      Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure, s1]
  have hPost := authorizedUpgrade_updates_wasm_and_preserves_storage hUpg
  have hv1 : getSchemaVersion ctx s1 = .ok 0 := hPost.2.2.2.trans hv0
  obtain ⟨s2, hSet2, hv2⟩ := setSchemaVersion_ok ctx s1 2
  have hMig : migrateToVersion ctx s1 2 (fun s => .ok ((), s)) = .ok ((), s2) := by
    have hlt : (0 : UInt32) < 2 := by decide
    simp [migrateToVersion, hv1, hlt, hSet2, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hReplay := (migrateToVersion_then_replay_rejected (fun s => .ok ((), s)) hMig (UInt32.le_refl _)).1
  exact ⟨s1, s2, hUpg, hPost.1, hMig, hv2, hReplay⟩

#assert_module_standard_axioms

end SorobanLean.OpenZeppelin.Upgradeable
