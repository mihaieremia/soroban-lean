import SorobanLean.Host.ContractTtl
import SorobanLean.Host.GuestStorage
import SorobanLean.Host.GuestObjects

namespace SorobanLean.Host.GuestExecutableStorage

open SorobanLean.Wasm

def validatePut (ctx : ContractTtl.Context) (ledger : ContractTtl.State)
    (durability : Storage.Durability) (key value : RuntimeVal) : Except Trap Unit := do
  let .executableTag _ := key | return ()
  unless durability = .persistent do
    throw (GuestStorage.errorTrap .invalidInput)
  let .bytes bytes := value | throw (GuestStorage.errorTrap .invalidInput)
  let hash ← (Int256Codec.u256_val_from_be_bytes bytes).mapError fun _ => .hostError 4 9
  let present ← (Storage.hasContractData ctx ledger .persistent (.code hash)).mapError
    GuestStorage.errorTrap
  unless present do
    throw (GuestStorage.errorTrap .missingValue)

def validateDel (key : RuntimeVal) : Except Trap Unit :=
  match key with
  | .executableTag _ => .error (GuestStorage.errorTrap .invalidAction)
  | _ => .ok ()

def validation (ctx : ContractTtl.Context) (ledger : ContractTtl.State)
    (decodeEntry : α → RuntimeVal) : GuestStorage.Validation RuntimeVal α where
  put durability key value := validatePut ctx ledger durability key (decodeEntry value)
  del _ key := validateDel key

abbrev FrameStore := Storage.State ContractTtl.Hash RuntimeVal GuestObjects.VectorEntry

def refOfSlot (slot : Storage.Slot ContractTtl.Hash RuntimeVal) : Option ContractTtl.RefKey :=
  match slot.durability, slot.key with
  | .persistent, .executableTag tag => some ⟨.contractAddress slot.contract, tag⟩
  | _, _ => none

def slotOfRef (reference : ContractTtl.RefKey) :
    Option (Storage.Slot ContractTtl.Hash RuntimeVal) :=
  match reference.owner with
  | .contractAddress contract => some ⟨contract, .persistent, .executableTag reference.tag⟩
  | _ => none

/-- The shared reference entry is visible to storage under its owner's persistent tag key. -/
def projectStorage (ledger : ContractTtl.State) (store : FrameStore) : FrameStore :=
  fun slot =>
    match refOfSlot slot with
    | none => store slot
    | some reference =>
      match ledger (ContractTtl.slot (.reference reference)) with
      | some ⟨.reference bytes, ttl⟩ => some ⟨⟨.bytes bytes, none⟩, ttl⟩
      | _ => store slot

private def encodePayload (value : RuntimeVal) : ContractTtl.Payload :=
  match value with
  | .bytes bytes => .reference bytes
  | _ => .other

/-- Reconcile the reference view after a successful operation. Code and instance
    entries belong to the contract-TTL state. -/
def projectReferences (store : FrameStore) (ledger : ContractTtl.State) : ContractTtl.State :=
  fun slot =>
    match slot.durability, slot.key with
    | .persistent, .reference reference =>
      match slotOfRef reference with
      | some dataSlot =>
        match store dataSlot with
        | some entry => some ⟨encodePayload entry.value.value, entry.liveUntilLedger⟩
        | none => ledger slot
      | none => ledger slot
    | _, _ => ledger slot

def effectiveReferences (store : FrameStore) (ledger : ContractTtl.State) : ContractTtl.State :=
  projectReferences (projectStorage ledger store) ledger

@[simp] theorem storage_projection_ordinary (ledger : ContractTtl.State) (store : FrameStore)
    (slot : Storage.Slot ContractTtl.Hash RuntimeVal) (h : refOfSlot slot = none) :
    projectStorage ledger store slot = store slot := by
  simp [projectStorage, h]

@[simp] theorem storage_projection_reference (ledger : ContractTtl.State) (store : FrameStore)
    (contract : ContractTtl.Hash) (tag bytes : ByteArray) (ttl : Option UInt32)
    (h : ledger (ContractTtl.slot (.reference ⟨.contractAddress contract, tag⟩)) =
      some ⟨.reference bytes, ttl⟩) :
    projectStorage ledger store ⟨contract, .persistent, .executableTag tag⟩ =
      some ⟨⟨.bytes bytes, none⟩, ttl⟩ := by
  simp [projectStorage, refOfSlot, h]

@[simp] theorem reference_projection_storage (store : FrameStore) (ledger : ContractTtl.State)
    (contract : ContractTtl.Hash) (tag bytes : ByteArray) (ttl : Option UInt32)
    (source : Option GuestObjects.Word)
    (h : store ⟨contract, .persistent, .executableTag tag⟩ = some ⟨⟨.bytes bytes, source⟩, ttl⟩) :
    projectReferences store ledger (ContractTtl.slot (.reference ⟨.contractAddress contract, tag⟩)) =
      some ⟨.reference bytes, ttl⟩ := by
  simp [projectReferences, ContractTtl.slot, slotOfRef, h, encodePayload]

@[simp] theorem reference_projection_code (store : FrameStore) (ledger : ContractTtl.State)
    (hash : ContractTtl.Hash) :
    projectReferences store ledger (ContractTtl.slot (.code hash)) =
      ledger (ContractTtl.slot (.code hash)) := rfl

@[simp] theorem validate_put_nested_vector (ctx : ContractTtl.Context) (ledger : ContractTtl.State)
    (durability : Storage.Durability) (items : List RuntimeVal) (value : RuntimeVal) :
    validatePut ctx ledger durability (.vector items) value = .ok () := rfl

@[simp] theorem validate_put_nested_map (ctx : ContractTtl.Context) (ledger : ContractTtl.State)
    (durability : Storage.Durability) (entries : List (RuntimeVal × RuntimeVal)) (value : RuntimeVal) :
    validatePut ctx ledger durability (.map entries) value = .ok () := rfl

@[simp] theorem validate_put_tag_durability (ctx : ContractTtl.Context) (ledger : ContractTtl.State)
    (durability : Storage.Durability) (tag : ByteArray) (value : RuntimeVal)
    (h : durability ≠ .persistent) :
    validatePut ctx ledger durability (.executableTag tag) value =
      .error (GuestStorage.errorTrap .invalidInput) := by
  cases durability <;> simp_all [validatePut] <;> rfl

theorem validate_put_tag_bad_hash_size (ctx : ContractTtl.Context) (ledger : ContractTtl.State)
    (tag bytes : ByteArray) (h : bytes.size ≠ 32) :
    validatePut ctx ledger .persistent (.executableTag tag) (.bytes bytes) =
      .error (.hostError 4 9) := by
  cases decoded : Int256Codec.u256_val_from_be_bytes bytes with
  | error cause => simp [validatePut, decoded, Bind.bind, Except.bind, Except.mapError]
  | ok hash =>
    have spec := Int256Codec.u256_val_from_be_bytes_spec bytes
    simp [decoded, h, Except.map] at spec

theorem validate_put_tag_hash (ctx : ContractTtl.Context) (ledger : ContractTtl.State)
    (tag bytes : ByteArray) (hash : ContractTtl.Hash)
    (decoded : Int256Codec.u256_val_from_be_bytes bytes = .ok hash) :
    validatePut ctx ledger .persistent (.executableTag tag) (.bytes bytes) =
      match Storage.hasContractData ctx ledger .persistent (.code hash) with
      | .error err => .error (GuestStorage.errorTrap err)
      | .ok false => .error (GuestStorage.errorTrap .missingValue)
      | .ok true => .ok () := by
  simp only [validatePut, ↓reduceIte, decoded, Bind.bind, Except.bind, Except.mapError]
  cases Storage.hasContractData ctx ledger .persistent (.code hash) with
  | error err => rfl
  | ok present => cases present <;> rfl

@[simp] theorem validate_del_tag (tag : ByteArray) :
    validateDel (.executableTag tag) = .error (GuestStorage.errorTrap .invalidAction) := rfl

end SorobanLean.Host.GuestExecutableStorage
