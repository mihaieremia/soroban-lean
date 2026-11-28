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

@[simp] theorem context_slot (ctx : Context) (key : Key) :
    ctx.slot .persistent key = slot key := by
  cases ctx
  rfl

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
  unfold decodeScope
  split
  · rename_i equal
    exact (by
      have zero : raw = 0 := BitVec.eq_of_toNat_eq equal
      simp [zero])
  · rename_i equal
    exact (by
      have one : raw = 1 := BitVec.eq_of_toNat_eq equal
      simp [one])
  · rename_i equal
    exact (by
      have two : raw = 2 := BitVec.eq_of_toNat_eq equal
      simp [two])
  · rename_i zero one two
    have notZero : raw ≠ 0 := fun equal => zero (congrArg BitVec.toNat equal)
    have notOne : raw ≠ 1 := fun equal => one (congrArg BitVec.toNat equal)
    have notTwo : raw ≠ 2 := fun equal => two (congrArg BitVec.toNat equal)
    rw [ite_eq_right notZero, ite_eq_right notOne, ite_eq_right notTwo]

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
    (found : state (slot key) = some entry) :
    readPayload ctx state key = .ok entry.value := by
  simp [readPayload, Storage.getContractData, access, Storage.valueAt, found, Bind.bind,
    Except.bind, Except.mapError, Pure.pure, Except.pure]

theorem load_instance_present (ctx : Context) (state : State) (contractId : Hash)
    (executable : Executable) (deadline : Option UInt32)
    (access : Storage.enforce ctx (slot (.instance contractId)) .readOnly = .ok ())
    (found : state (slot (.instance contractId)) = some ⟨.instance executable, deadline⟩) :
    loadInstance ctx state contractId = .ok executable := by
  simp [loadInstance, read_payload_entry ctx state _ _ access found, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

theorem load_instance_missing (ctx : Context) (state : State) (contractId : Hash)
    (access : Storage.enforce ctx (slot (.instance contractId)) .readOnly = .ok ())
    (missing : state (slot (.instance contractId)) = none) :
    loadInstance ctx state contractId = .error (.storage .missingValue) := by
  simp [loadInstance, readPayload, Storage.getContractData, access, Storage.valueAt, missing,
    Bind.bind, Except.bind, Except.mapError]
  rfl

theorem load_instance_invalid (ctx : Context) (state : State) (contractId : Hash)
    (entry : Storage.Entry Payload)
    (access : Storage.enforce ctx (slot (.instance contractId)) .readOnly = .ok ())
    (found : state (slot (.instance contractId)) = some entry)
    (invalid : ∀ executable, entry.value ≠ .instance executable) :
    loadInstance ctx state contractId = .error (.storage .storageInternalError) := by
  simp only [loadInstance, read_payload_entry ctx state _ entry access found, Bind.bind,
    Except.bind]
  cases h : entry.value with
  | «instance» executable => exact False.elim (invalid executable h)
  | wasmCode | wasmBytes | reference | other => rfl

theorem resolve_reference_found (ctx : Context) (state : State) (reference : RefKey)
    (hash : Hash) (deadline : Option UInt32)
    (access : Storage.enforce ctx (slot (.reference reference)) .readOnly = .ok ())
    (found : state (slot (.reference reference)) =
      some ⟨.reference (Int256Codec.u256_val_to_be_bytes hash), deadline⟩) :
    resolveReference ctx state reference = .ok hash := by
  simp [resolveReference, read_payload_entry ctx state _ _ access found, Bind.bind, Except.bind,
    Int256Codec.u256_be_bytes_roundtrip, Except.mapError]

theorem resolve_reference_bad_size (ctx : Context) (state : State) (reference : RefKey)
    (bytes : ByteArray) (deadline : Option UInt32)
    (access : Storage.enforce ctx (slot (.reference reference)) .readOnly = .ok ())
    (found : state (slot (.reference reference)) = some ⟨.reference bytes, deadline⟩)
    (wrongSize : bytes.size ≠ 32) :
    resolveReference ctx state reference = .error .unexpectedHashSize := by
  have parsed := Int256Codec.u256_val_from_be_bytes_spec bytes
  cases result : Int256Codec.u256_val_from_be_bytes bytes with
  | error cause =>
    simp [resolveReference, read_payload_entry ctx state _ _ access found, Bind.bind, Except.bind,
      result, Except.mapError]
  | ok hash => simp [result, Except.map, wrongSize] at parsed

theorem extend_entry_other_slot (ctx : Context) (state next : State) (time : Storage.LedgerTime)
    (key : Key) (extension : Extension) (other : Slot)
    (unrelated : other ≠ slot key) (success : extendEntry ctx state time key extension = .ok next) :
    next other = state other := by
  have different : other ≠ ctx.slot .persistent key := by simpa using unrelated
  cases extension with
  | threshold threshold target =>
    cases result : Storage.extendContractDataTtl ctx state time .persistent key threshold target with
    | error cause => simp [extendEntry, result, Except.mapError] at success
    | ok updated =>
      simp [extendEntry, result, Except.mapError] at success
      exact success ▸ Storage.extend_contract_data_ttl_other_slot ctx state updated time
        .persistent key threshold target result other different
  | limited target minimum maximum =>
    cases result : Storage.extendContractDataTtlV2 ctx state time .persistent key target minimum maximum with
    | error cause => simp [extendEntry, result, Except.mapError] at success
    | ok updated =>
      simp [extendEntry, result, Except.mapError] at success
      exact success ▸ Storage.extend_contract_data_ttl_v2_other_slot ctx state updated time
        .persistent key target minimum maximum result other different

private theorem apply_ttl_preserves_payload (state : State) (key : Slot)
    (entry : Storage.TtlEntry Payload) (deadline : UInt32)
    (found : state key = some ⟨entry.value, some entry.liveUntil⟩) (other : Slot) :
    Storage.valueAt (Storage.applyTtl state key entry deadline) other =
      Storage.valueAt state other := by
  by_cases same : other = key
  · subst other
    unfold Storage.valueAt
    rw [Storage.apply_ttl_at_slot state key entry deadline found, found]
    rfl
  · unfold Storage.valueAt
    rw [Storage.apply_ttl_other_slot state key other entry deadline same]

theorem extend_entry_preserves_payload (ctx : Context) (state next : State)
    (time : Storage.LedgerTime) (key : Key) (extension : Extension) (other : Slot)
    (success : extendEntry ctx state time key extension = .ok next) :
    Storage.valueAt next other = Storage.valueAt state other := by
  have ledger : Storage.Durability.persistent ≠ .instance := by decide
  cases extension with
  | threshold threshold target =>
    simp only [extendEntry, Storage.extend_contract_data_ttl_spec, context_slot, ite_eq_right ledger]
      at success
    by_cases invalid : target.toNat < threshold.toNat
    · rw [ite_eq_left invalid] at success
      contradiction
    · rw [ite_eq_right invalid] at success
      cases loaded : Storage.prepareTtl ctx state time (slot key) target with
      | error cause =>
        rw [loaded] at success
        contradiction
      | ok entry =>
        rw [loaded] at success
        simp only [Except.map, Except.mapError, Except.ok.injEq] at success
        split at success
        · subst next
          exact apply_ttl_preserves_payload _ _ _ _
            (Storage.prepare_ttl_entry ctx state time _ target entry loaded) other
        · subst next
          rfl
  | limited target minimum maximum =>
    simp only [extendEntry, Storage.extend_contract_data_ttl_v2_spec, context_slot, ite_eq_right ledger]
      at success
    by_cases invalid : maximum.toNat < minimum.toNat
    · rw [ite_eq_left invalid] at success
      contradiction
    · rw [ite_eq_right invalid] at success
      cases loaded : Storage.prepareTtl ctx state time (slot key) target with
      | error cause =>
        rw [loaded] at success
        contradiction
      | ok entry =>
        rw [loaded] at success
        dsimp only at success
        split at success
        · cases success
          rfl
        · split at success
          · contradiction
          · cases success
            exact apply_ttl_preserves_payload _ _ _ _
              (Storage.prepare_ttl_entry ctx state time _ target entry loaded) other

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
    (contractId hash : Hash) (extension : Extension)
    (loaded : loadInstance ctx state contractId = .ok (.wasm hash)) :
    extendExecutable ctx state time contractId extension =
      extendEntry ctx state time (.code hash) extension := by
  simp [extendExecutable, loaded, Bind.bind, Except.bind]

theorem extend_executable_asset (ctx : Context) (state : State) (time : Storage.LedgerTime)
    (contractId : Hash) (extension : Extension)
    (loaded : loadInstance ctx state contractId = .ok .stellarAsset) :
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
  unfold extendCode at success
  rw [extend_executable_wasm _ _ _ _ _ _ loaded] at success
  exact extend_entry_other_slot _ _ _ _ _ _ _ (by simp [slot]) success

theorem extend_executable_preserves_instances (ctx : Context) (state next : State)
    (time : Storage.LedgerTime) (contractId otherId : Hash) (extension : Extension)
    (success : extendExecutable ctx state time contractId extension = .ok next) :
    next (slot (.instance otherId)) = state (slot (.instance otherId)) := by
  cases loaded : loadInstance ctx state contractId with
  | error cause => simp [extend_executable_missing _ _ _ _ _ _ loaded] at success
  | ok executable =>
    cases executable with
    | wasm hash =>
      rw [extend_executable_wasm _ _ _ _ _ _ loaded] at success
      exact extend_entry_other_slot _ _ _ _ _ _ _ (by simp [slot]) success
    | stellarAsset =>
      rw [extend_executable_asset _ _ _ _ _ loaded] at success
      cases success
      rfl
    | externalRef reference =>
      rw [extend_executable_external _ _ _ _ _ _ loaded] at success
      cases refResult : extendEntry ctx state time (.reference reference) extension with
      | error cause => simp [refResult, Bind.bind, Except.bind] at success
      | ok withReference =>
        simp only [refResult, Bind.bind, Except.bind] at success
        cases resolved : resolveReference ctx withReference reference with
        | error cause => simp [resolved] at success
        | ok hash =>
          simp only [resolved] at success
          have afterCode := extend_entry_other_slot ctx withReference next time (.code hash)
            extension (slot (.instance otherId)) (by simp [slot]) success
          have afterRef := extend_entry_other_slot ctx state withReference time
            (.reference reference) extension (slot (.instance otherId)) (by simp [slot]) refResult
          exact afterCode.trans afterRef

theorem extend_both_spec (ctx : Context) (state : State) (time : Storage.LedgerTime)
    (contractId : Hash) (threshold target : UInt32) :
    extendBoth ctx state time contractId threshold target =
      (extendInstance ctx state time contractId threshold target).bind fun afterInstance =>
        extendCode ctx afterInstance time contractId threshold target := rfl

theorem extend_both_instance_error (ctx : Context) (state : State) (time : Storage.LedgerTime)
    (contractId : Hash) (threshold target : UInt32) (cause : Error)
    (failed : extendInstance ctx state time contractId threshold target = .error cause) :
    extendBoth ctx state time contractId threshold target = .error cause := by
  simp [extend_both_spec, failed, Except.bind]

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

theorem extend_both_preserves_other_instances (ctx : Context) (state next : State)
    (time : Storage.LedgerTime) (contractId otherId : Hash) (threshold target : UInt32)
    (unrelated : otherId ≠ contractId)
    (success : extendBoth ctx state time contractId threshold target = .ok next) :
    next (slot (.instance otherId)) = state (slot (.instance otherId)) := by
  rw [extend_both_spec] at success
  cases instanceResult : extendInstance ctx state time contractId threshold target with
  | error cause => simp [instanceResult, Except.bind] at success
  | ok afterInstance =>
    simp only [instanceResult, Except.bind] at success
    exact (extend_executable_preserves_instances ctx afterInstance next time contractId otherId
      (.threshold threshold target) success).trans
      (extend_entry_other_slot ctx state afterInstance time (.instance contractId)
        (.threshold threshold target) (slot (.instance otherId)) (by simp [slot, unrelated]) instanceResult)

theorem extend_v2_preserves_other_instances (ctx : Context) (state next : State)
    (time : Storage.LedgerTime) (contractId otherId : Hash) (scope : Scope)
    (target minimum maximum : UInt32) (unrelated : otherId ≠ contractId)
    (success : extendV2 ctx state time contractId scope target minimum maximum = .ok next) :
    next (slot (.instance otherId)) = state (slot (.instance otherId)) := by
  have different : slot (.instance otherId) ≠ slot (.instance contractId) := by simp [slot, unrelated]
  cases scope with
  | «instance» =>
    rw [extend_v2_instance] at success
    exact extend_entry_other_slot _ _ _ _ _ _ _ different success
  | code =>
    rw [extend_v2_code] at success
    exact extend_executable_preserves_instances _ _ _ _ _ _ _ success
  | both =>
    rw [extend_v2_both_spec] at success
    cases codeResult : extendExecutable ctx state time contractId (.limited target minimum maximum) with
    | error cause => simp [codeResult, Except.bind] at success
    | ok afterCode =>
      simp only [codeResult, Except.bind] at success
      exact (extend_entry_other_slot ctx afterCode next time (.instance contractId)
        (.limited target minimum maximum) (slot (.instance otherId)) different success).trans
        (extend_executable_preserves_instances _ _ _ _ _ _ _ codeResult)

end SorobanLean.Host.ContractTtl
