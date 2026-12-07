import SorobanLean.Host.ContractId
import SorobanLean.Host.ContractTtl
import SorobanLean.Host.Error

namespace SorobanLean.Host.ContractCreation

structure Request where
  preimage : ContractId.Preimage
  executable : ContractTtl.Executable
  constructorArgs : List RuntimeVal
  deriving DecidableEq

/-- System events and auth contexts encode the stored executable, including the owner and tag for a reference. -/
def executableValue : ContractTtl.Executable → RuntimeVal
  | .wasm hash => .vector [.symbol "Wasm".toUTF8, .bytes (Int256Codec.u256_val_to_be_bytes hash)]
  | .stellarAsset => .vector [.symbol "StellarAsset".toUTF8]
  | .externalRef reference =>
    .vector [.symbol "ExternalRef".toUTF8,
      .map [(.symbol "owner".toUTF8, reference.owner), (.symbol "tag".toUTF8, .string reference.tag)]]

def Request.deployer (request : Request) : Option StrKey.Address :=
  match request.preimage with
  | .fromAddress address _ => some address
  | .fromAsset _ => none

def compatible : ContractId.Preimage → ContractTtl.Executable → Bool
  | .fromAddress .., .wasm _ | .fromAddress .., .externalRef _ | .fromAsset _, .stellarAsset => true
  | _, _ => false

private def has (ctx : ContractTtl.Context) (state : ContractTtl.State) (key : ContractTtl.Key) :
    Except HostError Bool :=
  (Storage.hasContractData ctx state .persistent key).mapError HostError.ofStorageError

/-- Creation checks the presence of a code or reference entry. Reference
    resolution and executable validation belong to constructor dispatch. -/
def executablePresent (ctx : ContractTtl.Context) (state : ContractTtl.State) :
    ContractTtl.Executable → Except HostError Bool
  | .wasm hash => has ctx state (.code hash)
  | .externalRef reference => has ctx state (.reference reference)
  | .stellarAsset => .ok true

/-- Stage a fresh instance after deployer authorization. The caller commits the
    returned state only if initialization or the constructor succeeds. -/
def stage (network : ContractId.NetworkId) (ctx : ContractTtl.Context)
    (state : ContractTtl.State) (request : Request) : Except HostError (ContractTtl.Hash × ContractTtl.State) := do
  unless compatible request.preimage request.executable do throw (.hostError 8 2)
  let id := ContractId.derive network request.preimage
  if ← has ctx state (.instance id) then throw (.hostError 3 4)
  unless ← executablePresent ctx state request.executable do throw (.hostError 3 3)
  let next ← (Storage.putContractData ctx state .persistent (.instance id)
    (.instance request.executable)).mapError HostError.ofStorageError
  return (id, next)

theorem rejects_mismatched_executable (network : ContractId.NetworkId) (ctx : ContractTtl.Context)
    (state : ContractTtl.State) (request : Request)
    (mismatch : compatible request.preimage request.executable = false) :
    stage network ctx state request = .error (.hostError 8 2) := by
  simp [stage, mismatch, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem duplicate_precedes_executable_lookup (network : ContractId.NetworkId)
    (ctx : ContractTtl.Context) (state : ContractTtl.State) (request : Request)
    (valid : compatible request.preimage request.executable = true)
    (existing : Storage.hasContractData ctx state .persistent
      (.instance (ContractId.derive network request.preimage)) = .ok true) :
    stage network ctx state request = .error (.hostError 3 4) := by
  simp [stage, has, valid, existing, Except.mapError, Bind.bind, Except.bind,
    throw, throwThe, MonadExceptOf.throw]

theorem missing_executable (network : ContractId.NetworkId)
    (ctx : ContractTtl.Context) (state : ContractTtl.State) (request : Request)
    (valid : compatible request.preimage request.executable = true)
    (fresh : Storage.hasContractData ctx state .persistent
      (.instance (ContractId.derive network request.preimage)) = .ok false)
    (missing : executablePresent ctx state request.executable = .ok false) :
    stage network ctx state request = .error (.hostError 3 3) := by
  simp [stage, has, valid, fresh, missing, Except.mapError, Bind.bind, Except.bind,
    throw, throwThe, MonadExceptOf.throw]

theorem stage_effect (network : ContractId.NetworkId) (ctx : ContractTtl.Context)
    (state next : ContractTtl.State) (request : Request) (id : ContractTtl.Hash)
    (success : stage network ctx state request = .ok (id, next)) :
    id = ContractId.derive network request.preimage ∧
      state (ContractTtl.slot (.instance id)) = none ∧
      next (ContractTtl.slot (.instance id)) =
        some ⟨.instance request.executable, some ctx.persistentMinLiveUntil⟩ ∧
      ∀ other, other ≠ ContractTtl.slot (.instance id) → next other = state other := by
  let derived := ContractId.derive network request.preimage
  unfold stage at success
  cases valid : compatible request.preimage request.executable <;>
    simp [valid, has, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at success
  cases existing : Storage.hasContractData ctx state .persistent (.instance derived) <;>
    simp [derived, existing, Except.mapError] at success
  rename_i existingValue; cases existingValue <;> simp at success
  cases present : executablePresent ctx state request.executable <;> simp [present] at success
  rename_i presentValue; cases presentValue <;> simp at success
  cases wrote : Storage.putContractData ctx state .persistent (.instance derived)
      (.instance request.executable) <;> simp [derived, wrote, Pure.pure, Except.pure] at success
  rename_i written; obtain ⟨rfl, rfl⟩ := success
  have absent : state (ContractTtl.slot (.instance derived)) = none := by
    rw [Storage.has_contract_data_spec, ContractTtl.context_slot] at existing
    cases enforced : Storage.enforce ctx (ContractTtl.slot (.instance derived)) .readOnly <;>
      simp [enforced, Except.map] at existing
    cases entry : state (ContractTtl.slot (.instance derived)) <;>
      simp [Storage.valueAt, entry] at existing ⊢
  obtain ⟨_, _, hother⟩ := Storage.put_contract_data_effect _ _ _ _ _ _ wrote
  simp only [ContractTtl.context_slot] at hother
  have hnone : written (ContractTtl.slot (.instance derived)) =
      some ⟨.instance request.executable, some ctx.persistentMinLiveUntil⟩ := by
    have hw := Storage.write_access_of_put_contract_data_ok _ _ _ _ _ _ wrote
    rw [Storage.put_contract_data_spec, ContractTtl.context_slot] at wrote
    simp only [ContractTtl.context_slot] at hw
    simp [hw, absent, Storage.Context.ttlForNewEntry] at wrote
    subst written; simp
  exact ⟨rfl, absent, hnone, hother⟩

theorem stage_preserves_other_instances (network : ContractId.NetworkId) (ctx : ContractTtl.Context)
    (state next : ContractTtl.State) (request : Request) (id otherId : ContractTtl.Hash)
    (unrelated : otherId ≠ id) (success : stage network ctx state request = .ok (id, next)) :
    next (ContractTtl.slot (.instance otherId)) = state (ContractTtl.slot (.instance otherId)) :=
  (stage_effect network ctx state next request id success).2.2.2 _ (by simp [ContractTtl.slot, unrelated])

theorem stage_preserves_non_instance (network : ContractId.NetworkId) (ctx : ContractTtl.Context)
    (state next : ContractTtl.State) (request : Request) (id : ContractTtl.Hash)
    (success : stage network ctx state request = .ok (id, next))
    (slot : ContractTtl.Slot) (nonInstance : ∀ contractId, slot ≠ ContractTtl.slot (.instance contractId)) :
    next slot = state slot :=
  (stage_effect network ctx state next request id success).2.2.2 slot (nonInstance id)

theorem stage_load_instance (network : ContractId.NetworkId) (ctx : ContractTtl.Context)
    (state next : ContractTtl.State) (request : Request) (id : ContractTtl.Hash)
    (access : Storage.enforce ctx (ContractTtl.slot (.instance id)) .readOnly = .ok ())
    (success : stage network ctx state request = .ok (id, next)) :
    ContractTtl.loadInstance ctx next id = .ok request.executable :=
  ContractTtl.load_instance_present ctx next id request.executable (some ctx.persistentMinLiveUntil)
    access (stage_effect network ctx state next request id success).2.2.1

end SorobanLean.Host.ContractCreation
