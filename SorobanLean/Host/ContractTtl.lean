import SorobanLean.Host.Int256Codec
import SorobanLean.Host.RuntimeVal
import SorobanLean.Host.Storage

namespace SorobanLean.Host.ContractTtl

/-!
Protocol 30 contract instance and executable TTL transitions in enforcing mode.
Each key is a persistent ledger slot. The model starts from decoded, restored
ledger entries and a resolved current ledger and ceiling. Source-account and
contract-address marshalling, footprint recording, and metering are separate.
-/

abbrev Hash := BitVec 256

structure RefKey where
  owner : RuntimeVal
  tag : ByteArray
  deriving DecidableEq

inductive Executable where
  | wasm (hash : Hash)
  | stellarAsset
  | externalRef (reference : RefKey)
  deriving DecidableEq

inductive Key where
  | instance (contractId : Hash)
  | code (hash : Hash)
  | reference (reference : RefKey)
  deriving DecidableEq

/-- Keep malformed entry variants visible to the instance and reference lookups. -/
inductive Payload where
  | instance (executable : Executable)
  | wasmCode
  | wasmBytes (bytes : ByteArray)
  | reference (bytes : ByteArray)
  | other
  deriving DecidableEq

abbrev State := Storage.State Unit Key Payload
abbrev Context := Storage.Context Unit Key
abbrev Slot := Storage.Slot Unit Key

def slot (key : Key) : Slot := ⟨(), .persistent, key⟩

@[simp] theorem context_slot (ctx : Context) (key : Key) : ctx.slot .persistent key = slot key := by
  cases ctx; rfl

inductive Error where
  | storage (cause : Storage.Error)
  | unexpectedHashSize
  deriving DecidableEq, Repr

inductive Scope where
  | both
  | instance
  | code
  deriving DecidableEq, Repr

def decodeScope (raw : BitVec 64) : Option Scope :=
  match raw.toNat with
  | 0 => some .both
  | 1 => some .instance
  | 2 => some .code
  | _ => none

theorem decode_scope_spec (raw : BitVec 64) :
    decodeScope raw = (if raw = 0 then some .both else if raw = 1 then some .instance
      else if raw = 2 then some .code else none) := by
  simp only [decodeScope, ← BitVec.toNat_inj]
  rcases raw.toNat with _ | _ | _ | _ <;> simp

inductive Extension where
  | threshold (threshold target : UInt32)
  | limited (target minExtension maxExtension : UInt32)
  deriving DecidableEq, Repr

/-- All three lookup paths share the storage algorithm for persistent keys. -/
def extendEntry (ctx : Context) (state : State) (time : Storage.LedgerTime) (key : Key) :
    Extension → Except Error State
  | .threshold threshold target =>
    (Storage.extendContractDataTtl ctx state time .persistent key threshold target).mapError .storage
  | .limited target minExtension maxExtension =>
    (Storage.extendContractDataTtlV2 ctx state time .persistent key target minExtension maxExtension)
      |>.mapError .storage

private def readPayload (ctx : Context) (state : State) (key : Key) : Except Error Payload :=
  (Storage.getContractData ctx state .persistent key).mapError .storage

def loadInstance (ctx : Context) (state : State) (contractId : Hash) : Except Error Executable := do
  let .instance executable ← readPayload ctx state (.instance contractId)
    | throw (.storage .storageInternalError)
  return executable

def resolveReference (ctx : Context) (state : State) (reference : RefKey) : Except Error Hash := do
  let .reference bytes ← readPayload ctx state (.reference reference)
    | throw (.storage .storageInternalError)
  (Int256Codec.u256_val_from_be_bytes bytes).mapError fun _ => .unexpectedHashSize

/-- Code extension resolves the executable from storage. An external reference
    is itself extended before reading the Wasm hash it identifies. -/
def extendExecutable (ctx : Context) (state : State) (time : Storage.LedgerTime)
    (contractId : Hash) (extension : Extension) : Except Error State := do
  match ← loadInstance ctx state contractId with
  | .wasm hash => extendEntry ctx state time (.code hash) extension
  | .stellarAsset => return state
  | .externalRef reference =>
    let afterReference ← extendEntry ctx state time (.reference reference) extension
    let hash ← resolveReference ctx afterReference reference
    extendEntry ctx afterReference time (.code hash) extension

def extendInstance (ctx : Context) (state : State) (time : Storage.LedgerTime)
    (contractId : Hash) (threshold target : UInt32) : Except Error State :=
  extendEntry ctx state time (.instance contractId) (.threshold threshold target)

def extendCode (ctx : Context) (state : State) (time : Storage.LedgerTime)
    (contractId : Hash) (threshold target : UInt32) : Except Error State :=
  extendExecutable ctx state time contractId (.threshold threshold target)

/-- The two legacy combined imports extend the instance first. -/
def extendBoth (ctx : Context) (state : State) (time : Storage.LedgerTime)
    (contractId : Hash) (threshold target : UInt32) : Except Error State := do
  let afterInstance ← extendInstance ctx state time contractId threshold target
  extendCode ctx afterInstance time contractId threshold target

/-- The V2 combined import extends the code before the instance. -/
def extendV2 (ctx : Context) (state : State) (time : Storage.LedgerTime)
    (contractId : Hash) (scope : Scope) (target minExtension maxExtension : UInt32) :
    Except Error State := do
  let extension := .limited target minExtension maxExtension
  let afterCode ← if scope = .instance then pure state else
    extendExecutable ctx state time contractId extension
  if scope = .code then return afterCode
  extendEntry ctx afterCode time (.instance contractId) extension

private theorem read_payload_entry (ctx : Context) (state : State) (key : Key)
    (entry : Storage.Entry Payload) (access : Storage.enforce ctx (slot key) .readOnly = .ok ())
    (found : state (slot key) = some entry) : readPayload ctx state key = .ok entry.value := by
  simp [readPayload, Storage.getContractData, access, Storage.valueAt, found, Bind.bind,
    Except.bind, Except.mapError, Pure.pure, Except.pure]

theorem load_instance_present (ctx : Context) (state : State) (contractId : Hash)
    (executable : Executable) (deadline : Option UInt32)
    (access : Storage.enforce ctx (slot (.instance contractId)) .readOnly = .ok ())
    (found : state (slot (.instance contractId)) = some ⟨.instance executable, deadline⟩) :
    loadInstance ctx state contractId = .ok executable := by
  simp [loadInstance, read_payload_entry ctx state _ _ access found, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem load_instance_missing (ctx : Context) (state : State) (contractId : Hash)
    (access : Storage.enforce ctx (slot (.instance contractId)) .readOnly = .ok ())
    (missing : state (slot (.instance contractId)) = none) :
    loadInstance ctx state contractId = .error (.storage .missingValue) := by
  simp [loadInstance, readPayload, Storage.getContractData, access, Storage.valueAt, missing,
    Bind.bind, Except.bind, Except.mapError]; rfl

theorem load_instance_invalid (ctx : Context) (state : State) (contractId : Hash)
    (entry : Storage.Entry Payload) (access : Storage.enforce ctx (slot (.instance contractId)) .readOnly = .ok ())
    (found : state (slot (.instance contractId)) = some entry)
    (invalid : ∀ executable, entry.value ≠ .instance executable) :
    loadInstance ctx state contractId = .error (.storage .storageInternalError) := by
  simp only [loadInstance, read_payload_entry ctx state _ entry access found, Bind.bind, Except.bind]
  cases h : entry.value with | «instance» e => exact False.elim (invalid e h) | _ => rfl

theorem resolve_reference_found (ctx : Context) (state : State) (reference : RefKey)
    (hash : Hash) (deadline : Option UInt32)
    (access : Storage.enforce ctx (slot (.reference reference)) .readOnly = .ok ())
    (found : state (slot (.reference reference)) = some ⟨.reference (Int256Codec.u256_val_to_be_bytes hash), deadline⟩) :
    resolveReference ctx state reference = .ok hash := by
  simp [resolveReference, read_payload_entry ctx state _ _ access found, Bind.bind, Except.bind,
    Int256Codec.u256_be_bytes_roundtrip, Except.mapError]

private theorem from_be_bytes_error_of_ne_32 {bytes : ByteArray} (badSize : bytes.size ≠ 32) :
    ∃ cause, Int256Codec.u256_val_from_be_bytes bytes = .error cause := by
  have parsed := Int256Codec.u256_val_from_be_bytes_spec bytes
  cases result : Int256Codec.u256_val_from_be_bytes bytes with
  | error cause => exact ⟨cause, rfl⟩
  | ok _ => simp [result, Except.map, badSize] at parsed

theorem resolve_reference_bad_size (ctx : Context) (state : State) (reference : RefKey)
    (bytes : ByteArray) (deadline : Option UInt32)
    (access : Storage.enforce ctx (slot (.reference reference)) .readOnly = .ok ())
    (found : state (slot (.reference reference)) = some ⟨.reference bytes, deadline⟩)
    (wrongSize : bytes.size ≠ 32) : resolveReference ctx state reference = .error .unexpectedHashSize := by
  obtain ⟨_, result⟩ := from_be_bytes_error_of_ne_32 wrongSize
  simp [resolveReference, read_payload_entry ctx state _ _ access found, Bind.bind, Except.bind, result, Except.mapError]

private theorem extend_entry_elim (P : State → Prop)
    {ctx : Context} {state next : State} {time : Storage.LedgerTime} {key : Key} {extension : Extension}
    (hT : ∀ t target, Storage.extendContractDataTtl ctx state time .persistent key t target = .ok next → P next)
    (hL : ∀ target minE maxE,
      Storage.extendContractDataTtlV2 ctx state time .persistent key target minE maxE = .ok next → P next)
    (success : extendEntry ctx state time key extension = .ok next) : P next := by
  cases extension with
  | threshold t target =>
    cases r : Storage.extendContractDataTtl ctx state time .persistent key t target <;>
      simp [extendEntry, r, Except.mapError] at success
    subst next; exact hT _ _ r
  | limited target minE maxE =>
    cases r : Storage.extendContractDataTtlV2 ctx state time .persistent key target minE maxE <;>
      simp [extendEntry, r, Except.mapError] at success
    subst next; exact hL _ _ _ r

theorem extend_entry_other_slot (ctx : Context) (state next : State) (time : Storage.LedgerTime)
    (key : Key) (extension : Extension) (other : Slot)
    (unrelated : other ≠ slot key) (success : extendEntry ctx state time key extension = .ok next) :
    next other = state other :=
  have different : other ≠ ctx.slot .persistent key := by simpa using unrelated
  extend_entry_elim (fun s => s other = state other)
    (fun _ _ r => Storage.extend_contract_data_ttl_other_slot _ _ _ _ _ _ _ _ r _ different)
    (fun _ _ _ r => Storage.extend_contract_data_ttl_v2_other_slot _ _ _ _ _ _ _ _ _ r _ different)
    success

theorem extend_entry_preserves_payload (ctx : Context) (state next : State)
    (time : Storage.LedgerTime) (key : Key) (extension : Extension) (other : Slot)
    (success : extendEntry ctx state time key extension = .ok next) :
    Storage.valueAt next other = Storage.valueAt state other :=
  extend_entry_elim (fun s => Storage.valueAt s other = Storage.valueAt state other)
    (fun _ _ r => Storage.extend_contract_data_ttl_preserves_value _ _ _ _ _ _ _ _ r other)
    (fun _ _ _ r => Storage.extend_contract_data_ttl_v2_preserves_value _ _ _ _ _ _ _ _ _ r other)
    success

theorem extend_instance_spec (ctx : Context) (state : State) (time : Storage.LedgerTime)
    (contractId : Hash) (threshold target : UInt32) :
    extendInstance ctx state time contractId threshold target =
      (Storage.extendContractDataTtl ctx state time .persistent (.instance contractId)
        threshold target).mapError .storage := rfl

theorem extend_executable_missing (ctx : Context) (state : State) (time : Storage.LedgerTime)
    (contractId : Hash) (extension : Extension) (cause : Error)
    (failed : loadInstance ctx state contractId = .error cause) :
    extendExecutable ctx state time contractId extension = .error cause := by
  simp [extendExecutable, failed, Bind.bind, Except.bind]

theorem extend_executable_wasm (ctx : Context) (state : State) (time : Storage.LedgerTime)
    (contractId hash : Hash) (extension : Extension) (loaded : loadInstance ctx state contractId = .ok (.wasm hash)) :
    extendExecutable ctx state time contractId extension = extendEntry ctx state time (.code hash) extension := by
  simp [extendExecutable, loaded, Bind.bind, Except.bind]

theorem extend_executable_asset (ctx : Context) (state : State) (time : Storage.LedgerTime)
    (contractId : Hash) (extension : Extension) (loaded : loadInstance ctx state contractId = .ok .stellarAsset) :
    extendExecutable ctx state time contractId extension = .ok state := by
  simp [extendExecutable, loaded, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem extend_executable_external (ctx : Context) (state : State) (time : Storage.LedgerTime)
    (contractId : Hash) (reference : RefKey) (extension : Extension)
    (loaded : loadInstance ctx state contractId = .ok (.externalRef reference)) :
    extendExecutable ctx state time contractId extension =
      (do
        let afterReference ← extendEntry ctx state time (.reference reference) extension
        let hash ← resolveReference ctx afterReference reference
        extendEntry ctx afterReference time (.code hash) extension) := by
  simp [extendExecutable, loaded, Bind.bind, Except.bind]

theorem extend_code_wasm_preserves_instance (ctx : Context) (state next : State)
    (time : Storage.LedgerTime) (contractId hash : Hash) (threshold target : UInt32)
    (loaded : loadInstance ctx state contractId = .ok (.wasm hash))
    (success : extendCode ctx state time contractId threshold target = .ok next) :
    next (slot (.instance contractId)) = state (slot (.instance contractId)) := by
  unfold extendCode at success; rw [extend_executable_wasm _ _ _ _ _ _ loaded] at success
  exact extend_entry_other_slot _ _ _ _ _ _ _ (by simp [slot]) success

private theorem extend_executable_rel {ctx : Context} {time : Storage.LedgerTime}
    (R : State → State → Prop)
    (hrefl : ∀ s, R s s) (htrans : ∀ {a b c}, R a b → R b c → R a c)
    (hcode : ∀ s s' hash ext, extendEntry ctx s time (.code hash) ext = .ok s' → R s s')
    (href : ∀ s s' ref ext, extendEntry ctx s time (.reference ref) ext = .ok s' → R s s')
    {contractId : Hash} {extension : Extension} {state next : State}
    (success : extendExecutable ctx state time contractId extension = .ok next) :
    R state next := by
  cases loaded : loadInstance ctx state contractId with
  | error _ => simp [extend_executable_missing _ _ _ _ _ _ loaded] at success
  | ok executable =>
    cases executable with
    | wasm hash =>
      rw [extend_executable_wasm _ _ _ _ _ _ loaded] at success
      exact hcode _ _ _ _ success
    | stellarAsset =>
      rw [extend_executable_asset _ _ _ _ _ loaded] at success
      cases success; exact hrefl _
    | externalRef reference =>
      rw [extend_executable_external _ _ _ _ _ _ loaded] at success
      cases refResult : extendEntry ctx state time (.reference reference) extension <;>
        simp [refResult, Bind.bind, Except.bind] at success
      rename_i withReference
      cases resolved : resolveReference ctx withReference reference <;> simp [resolved] at success
      exact htrans (href _ _ _ _ refResult) (hcode _ _ _ _ success)

theorem extend_executable_preserves_instances (ctx : Context) (state next : State)
    (time : Storage.LedgerTime) (contractId otherId : Hash) (extension : Extension)
    (success : extendExecutable ctx state time contractId extension = .ok next) :
    next (slot (.instance otherId)) = state (slot (.instance otherId)) :=
  extend_executable_rel (fun a b => b (slot (.instance otherId)) = a (slot (.instance otherId)))
    (fun _ => rfl) (fun h1 h2 => h2.trans h1)
    (fun _ _ hash _ h => extend_entry_other_slot _ _ _ _ (.code hash) _ (slot (.instance otherId)) (by simp [slot]) h)
    (fun _ _ ref _ h => extend_entry_other_slot _ _ _ _ (.reference ref) _ (slot (.instance otherId)) (by simp [slot]) h)
    success

theorem extend_executable_preserves_payload (ctx : Context) (state next : State)
    (time : Storage.LedgerTime) (contractId : Hash) (extension : Extension) (other : Slot)
    (success : extendExecutable ctx state time contractId extension = .ok next) :
    Storage.valueAt next other = Storage.valueAt state other :=
  extend_executable_rel (fun a b => Storage.valueAt b other = Storage.valueAt a other)
    (fun _ => rfl) (fun h1 h2 => h2.trans h1)
    (fun _ _ _ _ h => extend_entry_preserves_payload _ _ _ _ _ _ _ h)
    (fun _ _ _ _ h => extend_entry_preserves_payload _ _ _ _ _ _ _ h)
    success

theorem extend_both_spec (ctx : Context) (state : State) (time : Storage.LedgerTime)
    (contractId : Hash) (threshold target : UInt32) :
    extendBoth ctx state time contractId threshold target =
      (extendInstance ctx state time contractId threshold target).bind fun afterInstance =>
        extendCode ctx afterInstance time contractId threshold target := rfl

theorem extend_both_instance_error (ctx : Context) (state : State) (time : Storage.LedgerTime)
    (contractId : Hash) (threshold target : UInt32) (cause : Error)
    (failed : extendInstance ctx state time contractId threshold target = .error cause) :
    extendBoth ctx state time contractId threshold target = .error cause := by simp [extend_both_spec, failed, Except.bind]

theorem extend_v2_instance (ctx : Context) (state : State) (time : Storage.LedgerTime)
    (contractId : Hash) (target minimum maximum : UInt32) :
    extendV2 ctx state time contractId .instance target minimum maximum =
      extendEntry ctx state time (.instance contractId) (.limited target minimum maximum) := by
  simp [extendV2, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem extend_v2_code (ctx : Context) (state : State) (time : Storage.LedgerTime)
    (contractId : Hash) (target minimum maximum : UInt32) :
    extendV2 ctx state time contractId .code target minimum maximum =
      extendExecutable ctx state time contractId (.limited target minimum maximum) := by
  cases status : extendExecutable ctx state time contractId (.limited target minimum maximum) <;>
    simp [extendV2, status, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem extend_v2_both_spec (ctx : Context) (state : State) (time : Storage.LedgerTime)
    (contractId : Hash) (target minimum maximum : UInt32) :
    extendV2 ctx state time contractId .both target minimum maximum =
      (extendExecutable ctx state time contractId (.limited target minimum maximum)).bind fun afterCode =>
        extendEntry ctx afterCode time (.instance contractId) (.limited target minimum maximum) := by
  simp [extendV2, Bind.bind, Except.bind]

theorem extend_v2_both_code_error (ctx : Context) (state : State) (time : Storage.LedgerTime)
    (contractId : Hash) (target minimum maximum : UInt32) (cause : Error)
    (failed : extendExecutable ctx state time contractId (.limited target minimum maximum) = .error cause) :
    extendV2 ctx state time contractId .both target minimum maximum = .error cause := by
  simp [extend_v2_both_spec, failed, Except.bind]

private theorem except_bind_ok {α β : Type} {x : Except Error α} {f : α → Except Error β} {b : β}
    (h : x.bind f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with | error _ => simp [Except.bind] at h | ok a => exact ⟨a, rfl, h⟩

theorem extend_both_preserves_other_instances (ctx : Context) (state next : State)
    (time : Storage.LedgerTime) (contractId otherId : Hash) (threshold target : UInt32)
    (unrelated : otherId ≠ contractId)
    (success : extendBoth ctx state time contractId threshold target = .ok next) :
    next (slot (.instance otherId)) = state (slot (.instance otherId)) := by
  obtain ⟨_, h1, h2⟩ := except_bind_ok success
  exact (extend_executable_preserves_instances _ _ _ _ _ _ _ h2).trans
    (extend_entry_other_slot _ _ _ _ _ _ _ (by simp [slot, unrelated]) h1)

theorem extend_both_preserves_payload (ctx : Context) (state next : State)
    (time : Storage.LedgerTime) (contractId : Hash) (threshold target : UInt32) (other : Slot)
    (success : extendBoth ctx state time contractId threshold target = .ok next) :
    Storage.valueAt next other = Storage.valueAt state other := by
  obtain ⟨_, h1, h2⟩ := except_bind_ok success
  exact (extend_executable_preserves_payload _ _ _ _ _ _ _ h2).trans
    (extend_entry_preserves_payload _ _ _ _ _ _ _ h1)

private theorem extend_v2_rel {ctx : Context} {time : Storage.LedgerTime}
    (R : State → State → Prop) (htrans : ∀ {a b c}, R a b → R b c → R a c)
    {contractId : Hash} {scope : Scope} {target minimum maximum : UInt32} {state next : State}
    (hinst : ∀ s s', extendEntry ctx s time (.instance contractId) (.limited target minimum maximum) = .ok s' → R s s')
    (hexec : ∀ s s', extendExecutable ctx s time contractId (.limited target minimum maximum) = .ok s' → R s s')
    (success : extendV2 ctx state time contractId scope target minimum maximum = .ok next) : R state next := by
  cases scope with
  | «instance» => rw [extend_v2_instance] at success; exact hinst _ _ success
  | code => rw [extend_v2_code] at success; exact hexec _ _ success
  | both =>
    rw [extend_v2_both_spec] at success
    obtain ⟨_, h1, h2⟩ := except_bind_ok success
    exact htrans (hexec _ _ h1) (hinst _ _ h2)

theorem extend_v2_preserves_other_instances (ctx : Context) (state next : State)
    (time : Storage.LedgerTime) (contractId otherId : Hash) (scope : Scope)
    (target minimum maximum : UInt32) (unrelated : otherId ≠ contractId)
    (success : extendV2 ctx state time contractId scope target minimum maximum = .ok next) :
    next (slot (.instance otherId)) = state (slot (.instance otherId)) :=
  extend_v2_rel (fun a b => b (slot (.instance otherId)) = a (slot (.instance otherId)))
    (fun h1 h2 => h2.trans h1)
    (fun _ _ h => extend_entry_other_slot _ _ _ _ (.instance contractId) _ (slot (.instance otherId))
      (by simp [slot, unrelated]) h)
    (fun _ _ h => extend_executable_preserves_instances _ _ _ _ _ _ _ h) success

theorem extend_v2_preserves_payload (ctx : Context) (state next : State)
    (time : Storage.LedgerTime) (contractId : Hash) (scope : Scope)
    (target minimum maximum : UInt32) (other : Slot)
    (success : extendV2 ctx state time contractId scope target minimum maximum = .ok next) :
    Storage.valueAt next other = Storage.valueAt state other :=
  extend_v2_rel (fun a b => Storage.valueAt b other = Storage.valueAt a other)
    (fun h1 h2 => h2.trans h1)
    (fun _ _ h => extend_entry_preserves_payload _ _ _ _ _ _ _ h)
    (fun _ _ h => extend_executable_preserves_payload _ _ _ _ _ _ _ h) success

/-- Validate `ExecutableTag` storage writes per `data_helper.rs::validate_put_contract_data`:
executable reference entries must be persistent, store a 32-byte Wasm hash, and point to
an existing `ContractCode` entry. -/
def validatePutContractData (ttlCtx : Context) (ttlState : State)
    (durability : Storage.Durability) (key value : RuntimeVal) : Except Error Unit := do
  match key with
  | .executableTag _ =>
    unless durability = .persistent do throw (.storage .invalidInput)
    let .bytes bytes := value | throw (.storage .invalidInput)
    let wasmHash ← (Int256Codec.u256_val_from_be_bytes bytes).mapError fun _ => .unexpectedHashSize
    let existsWasm ← (Storage.hasContractData ttlCtx ttlState .persistent (.code wasmHash)).mapError .storage
    unless existsWasm do throw (.storage .missingValue)
  | _ => pure ()

/-- Validate `ExecutableTag` storage deletions per `data_helper.rs::validate_del_contract_data`:
executable reference entries may never be deleted. -/
def validateDelContractData (key : RuntimeVal) : Except Error Unit :=
  match key with
  | .executableTag _ => .error (.storage .invalidAction)
  | _ => .ok ()

/-- `Storage.putContractData` on `RuntimeVal` keys/values guarded by `validatePutContractData`. -/
def putContractDataVal {ContractId : Type} [DecidableEq ContractId]
    (ctx : Storage.Context ContractId RuntimeVal)
    (state : Storage.State ContractId RuntimeVal RuntimeVal)
    (ttlCtx : Context) (ttlState : State)
    (durability : Storage.Durability) (key value : RuntimeVal) :
    Except Error (Storage.State ContractId RuntimeVal RuntimeVal) := do
  validatePutContractData ttlCtx ttlState durability key value
  (Storage.putContractData ctx state durability key value).mapError .storage

/-- `Storage.delContractData` on `RuntimeVal` keys/values guarded by `validateDelContractData`. -/
def delContractDataVal {ContractId : Type} [DecidableEq ContractId]
    (ctx : Storage.Context ContractId RuntimeVal)
    (state : Storage.State ContractId RuntimeVal RuntimeVal)
    (durability : Storage.Durability) (key : RuntimeVal) :
    Except Error (Storage.State ContractId RuntimeVal RuntimeVal) := do
  validateDelContractData key
  (Storage.delContractData ctx state durability key).mapError .storage

private theorem putContractDataVal_of_err {ContractId : Type} [DecidableEq ContractId]
    (ctx : Storage.Context ContractId RuntimeVal) (state : Storage.State ContractId RuntimeVal RuntimeVal)
    (ttlCtx : Context) (ttlState : State) (durability : Storage.Durability) (key value : RuntimeVal)
    (err : Error) (herr : validatePutContractData ttlCtx ttlState durability key value = .error err) :
    putContractDataVal ctx state ttlCtx ttlState durability key value = .error err := by
  simp [putContractDataVal, herr, Bind.bind, Except.bind]

theorem executable_tag_put_requires_persistent {ContractId : Type} [DecidableEq ContractId]
    (ctx : Storage.Context ContractId RuntimeVal) (state : Storage.State ContractId RuntimeVal RuntimeVal)
    (ttlCtx : Context) (ttlState : State) (durability : Storage.Durability)
    (tag : ByteArray) (value : RuntimeVal) (nonPersistent : durability ≠ .persistent) :
    putContractDataVal ctx state ttlCtx ttlState durability (.executableTag tag) value = .error (.storage .invalidInput) :=
  putContractDataVal_of_err _ _ _ _ _ _ _ _ (by
    simp [validatePutContractData, nonPersistent, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw])

theorem executable_tag_put_requires_bytes {ContractId : Type} [DecidableEq ContractId]
    (ctx : Storage.Context ContractId RuntimeVal) (state : Storage.State ContractId RuntimeVal RuntimeVal)
    (ttlCtx : Context) (ttlState : State) (tag : ByteArray) (value : RuntimeVal)
    (notBytes : ∀ b, value ≠ .bytes b) :
    putContractDataVal ctx state ttlCtx ttlState .persistent (.executableTag tag) value = .error (.storage .invalidInput) :=
  putContractDataVal_of_err _ _ _ _ _ _ _ _ (by
    cases value <;> first | exact False.elim (notBytes _ rfl) |
      simp [validatePutContractData, throw, throwThe, MonadExceptOf.throw])

theorem executable_tag_put_requires_32_bytes {ContractId : Type} [DecidableEq ContractId]
    (ctx : Storage.Context ContractId RuntimeVal) (state : Storage.State ContractId RuntimeVal RuntimeVal)
    (ttlCtx : Context) (ttlState : State) (tag bytes : ByteArray) (badSize : bytes.size ≠ 32) :
    putContractDataVal ctx state ttlCtx ttlState .persistent (.executableTag tag) (.bytes bytes) = .error .unexpectedHashSize :=
  putContractDataVal_of_err _ _ _ _ _ _ _ _ (by
    obtain ⟨_, hf⟩ := from_be_bytes_error_of_ne_32 badSize
    simp [validatePutContractData, hf, Except.mapError, Bind.bind, Except.bind])

theorem executable_tag_put_requires_existing_wasm {ContractId : Type} [DecidableEq ContractId]
    (ctx : Storage.Context ContractId RuntimeVal) (state : Storage.State ContractId RuntimeVal RuntimeVal)
    (ttlCtx : Context) (ttlState : State) (tag : ByteArray) (wasmHash : Hash)
    (missing : Storage.hasContractData ttlCtx ttlState .persistent (.code wasmHash) = .ok false) :
    putContractDataVal ctx state ttlCtx ttlState .persistent (.executableTag tag)
      (.bytes (Int256Codec.u256_val_to_be_bytes wasmHash)) = .error (.storage .missingValue) :=
  putContractDataVal_of_err _ _ _ _ _ _ _ _ (by
    simp [validatePutContractData, Int256Codec.u256_be_bytes_roundtrip, missing, Except.mapError,
      Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw])

theorem executable_tag_put_valid {ContractId : Type} [DecidableEq ContractId]
    (ctx : Storage.Context ContractId RuntimeVal) (state : Storage.State ContractId RuntimeVal RuntimeVal)
    (ttlCtx : Context) (ttlState : State) (tag : ByteArray) (wasmHash : Hash)
    (present : Storage.hasContractData ttlCtx ttlState .persistent (.code wasmHash) = .ok true) :
    putContractDataVal ctx state ttlCtx ttlState .persistent (.executableTag tag)
      (.bytes (Int256Codec.u256_val_to_be_bytes wasmHash)) =
      (Storage.putContractData ctx state .persistent (.executableTag tag)
        (.bytes (Int256Codec.u256_val_to_be_bytes wasmHash))).mapError .storage := by
  simp [putContractDataVal, validatePutContractData, Int256Codec.u256_be_bytes_roundtrip,
    present, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem executable_tag_del_rejected {ContractId : Type} [DecidableEq ContractId]
    (ctx : Storage.Context ContractId RuntimeVal) (state : Storage.State ContractId RuntimeVal RuntimeVal)
    (durability : Storage.Durability) (tag : ByteArray) :
    delContractDataVal ctx state durability (.executableTag tag) = .error (.storage .invalidAction) := by
  simp [delContractDataVal, validateDelContractData, Bind.bind, Except.bind]

end SorobanLean.Host.ContractTtl
