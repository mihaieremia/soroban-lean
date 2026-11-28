import SorobanLean.Host.GuestContractId
import SorobanLean.Host.GuestExecutableUpdate

namespace SorobanLean.Host.ContractCreation

open SorobanLean.Wasm
open GuestObjects (Table Word)

structure Request where
  preimage : ContractId.Preimage
  executable : ContractTtl.Executable
  constructorArgs : List RuntimeVal
  deriving DecidableEq

def Request.deployer (request : Request) : Option StrKey.Address :=
  match request.preimage with
  | .fromAddress address _ => some address
  | .fromAsset _ => none

def compatible : ContractId.Preimage → ContractTtl.Executable → Bool
  | .fromAddress .., .wasm _ | .fromAddress .., .externalRef _ | .fromAsset _, .stellarAsset => true
  | _, _ => false

private def has (ctx : ContractTtl.Context) (state : ContractTtl.State) (key : ContractTtl.Key) :
    Except Trap Bool :=
  (Storage.hasContractData ctx state .persistent key).mapError GuestStorage.errorTrap

/-- Creation checks the presence of a code or reference entry. Reference
    resolution and executable validation belong to constructor dispatch. -/
def executablePresent (ctx : ContractTtl.Context) (state : ContractTtl.State) :
    ContractTtl.Executable → Except Trap Bool
  | .wasm hash => has ctx state (.code hash)
  | .externalRef reference => has ctx state (.reference reference)
  | .stellarAsset => .ok true

/-- Stage a fresh instance after deployer authorization. The caller commits the
    returned state only if initialization or the constructor succeeds. -/
def stage (network : ContractId.NetworkId) (ctx : ContractTtl.Context)
    (state : ContractTtl.State) (request : Request) : Except Trap (ContractTtl.Hash × ContractTtl.State) := do
  unless compatible request.preimage request.executable do throw (.hostError 8 2)
  let id := ContractId.derive network request.preimage
  if ← has ctx state (.instance id) then throw (.hostError 3 4)
  unless ← executablePresent ctx state request.executable do throw (.hostError 3 3)
  let next ← (Storage.putContractData ctx state .persistent (.instance id)
    (.instance request.executable)).mapError GuestStorage.errorTrap
  return (id, next)

inductive Operation where
  | create | asset | withConstructor | externalRef
  deriving DecidableEq, Repr

def operation (imported : Import) : Option Operation :=
  match imported.moduleName, imported.fieldName with
  | "l", "3" => some .create
  | "l", "4" => some .asset
  | "l", "e" => some .withConstructor
  | "l", "i" => some .externalRef
  | _, _ => none

def supports (imported : Import) : Bool := (operation imported).isSome

private def Operation.arity : Operation → Nat
  | .create => 3
  | .asset => 1
  | .withConstructor => 4
  | .externalRef => 5

private def Operation.minimumProtocol : Operation → Option UInt32
  | .create | .asset => none
  | .withConstructor => some 22
  | .externalRef => some 28

def linkImport (wasm : Module) (imported : Import) : Except Trap Unit := do
  let some op := operation imported | throw .unsupportedImport
  if let some minimum := op.minimumProtocol then
    let version ← (SorobanMeta.check wasm).mapError fun failure =>
      .hostError failure.scError.1 failure.scError.2
    if version.protocol < minimum then throw (.hostError 1 6)
  let some signature := wasm.types[imported.typeIndex]? | throw .badIndex
  unless signature.params == Array.replicate op.arity .i64 && signature.result == some .i64 do
    throw .typeMismatch

def addressPreimage (objects : Table) (deployer salt : Word) : Except Trap ContractId.Preimage := do
  let address ← GuestContractId.readDeployer objects deployer
  let bytes ← GuestObjects.readBytesArgument objects salt
  return .fromAddress address (← GuestContractId.readSalt bytes)

def assetPreimage (objects : Table) (wire : Word) : Except Trap ContractId.Preimage := do
  let bytes ← GuestObjects.readBytesArgument objects wire
  return .fromAsset (← (ContractId.decodeAsset bytes).mapError GuestXdr.errorTrap)

private def readConstructorArgs (objects : Table) (wire : Word) : Except Trap (List RuntimeVal) :=
  GuestObjects.readVector objects (GuestObjects.canonicalObjectWord wire)

def decodeOp (objects : Table) : Operation → List Wasm.Value → Except Trap Request
  | .create, [.i64 deployer, .i64 hash, .i64 salt] => do
    let hash ← GuestExecutableUpdate.readHash objects hash
    let preimage ← addressPreimage objects deployer salt
    return ⟨preimage, .wasm hash, []⟩
  | .asset, [.i64 asset] => do
    return ⟨← assetPreimage objects asset, .stellarAsset, []⟩
  | .withConstructor, [.i64 deployer, .i64 hash, .i64 salt, .i64 args] => do
    let hash ← GuestExecutableUpdate.readHash objects hash
    let preimage ← addressPreimage objects deployer salt
    return ⟨preimage, .wasm hash, ← readConstructorArgs objects args⟩
  | .externalRef, [.i64 deployer, .i64 owner, .i64 tag, .i64 salt, .i64 args] => do
    let reference ← GuestExecutableUpdate.readReference objects owner tag
    let preimage ← addressPreimage objects deployer salt
    return ⟨preimage, .externalRef reference, ← readConstructorArgs objects args⟩
  | _, _ => .error .typeMismatch

def decode (objects : Table) (imported : Import) (args : Array Wasm.Value) : Except Trap Request := do
  let some op := operation imported | throw .unsupportedImport
  decodeOp objects op args.toList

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
  have derivedId : ContractId.derive network request.preimage = derived := rfl
  cases valid : compatible request.preimage request.executable with
  | false => rw [rejects_mismatched_executable _ _ _ _ valid] at success; contradiction
  | true =>
    cases existing : Storage.hasContractData ctx state .persistent (.instance derived) with
    | error failure =>
      simp [stage, has, derivedId,
        valid, existing, Bind.bind, Except.bind, Except.mapError] at success
    | ok existingValue =>
      cases existingValue
      · cases present : executablePresent ctx state request.executable with
        | error failure =>
          simp [stage, has, derivedId,
            valid, existing, present, Bind.bind, Except.bind, Except.mapError] at success
        | ok presentValue =>
          cases presentValue
          · rw [missing_executable network ctx state request valid existing present] at success
            contradiction
          · have absent : state (ContractTtl.slot (.instance derived)) = none := by
              rw [Storage.has_contract_data_spec, ContractTtl.context_slot] at existing
              cases enforced : Storage.enforce ctx (ContractTtl.slot (.instance derived)) .readOnly with
              | error failure => simp [enforced, Except.map] at existing
              | ok result =>
                cases entry : state (ContractTtl.slot (.instance derived)) <;>
                  simp [enforced, Except.map, Storage.valueAt, entry] at existing ⊢
            cases wrote : Storage.putContractData ctx state .persistent (.instance derived)
                (.instance request.executable) with
            | error failure =>
              simp [stage, has, derivedId,
                valid, existing, present, wrote, Bind.bind, Except.bind, Except.mapError] at success
            | ok written =>
              have selected : (derived, written) = (id, next) := by
                simpa [stage, has, derivedId,
                  valid, existing, present, wrote, Bind.bind, Except.bind,
                  Except.mapError, Pure.pure, Except.pure] using success
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj selected
              rw [Storage.put_contract_data_spec, ContractTtl.context_slot] at wrote
              cases writable : Storage.enforce ctx (ContractTtl.slot (.instance derived)) .readWrite with
              | error failure => simp [writable] at wrote
              | ok permitted =>
                cases permitted
                simp [writable, absent, Storage.Context.ttlForNewEntry] at wrote
                subst written
                exact ⟨rfl, absent, Storage.update_slot_same _ _ _, fun other different =>
                  Storage.update_slot_other _ _ _ _ different⟩
      · rw [duplicate_precedes_executable_lookup network ctx state request valid existing] at success
        contradiction

theorem decode_create (objects : Table) (deployer hash salt : Word)
    (preimage : ContractId.Preimage) (code : ContractTtl.Hash)
    (hashRead : GuestExecutableUpdate.readHash objects hash = .ok code)
    (preimageRead : addressPreimage objects deployer salt = .ok preimage) :
    decode objects ⟨"l", "3", typeIndex⟩ #[.i64 deployer, .i64 hash, .i64 salt] =
      .ok ⟨preimage, .wasm code, []⟩ := by
  simp [decode, operation, decodeOp, hashRead, preimageRead, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

theorem decode_asset (objects : Table) (wire : Word) (preimage : ContractId.Preimage)
    (read : assetPreimage objects wire = .ok preimage) :
    decode objects ⟨"l", "4", typeIndex⟩ #[.i64 wire] = .ok ⟨preimage, .stellarAsset, []⟩ := by
  simp [decode, operation, decodeOp, read, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem decode_with_constructor (objects : Table) (deployer hash salt args : Word)
    (preimage : ContractId.Preimage) (code : ContractTtl.Hash) (arguments : List RuntimeVal)
    (hashRead : GuestExecutableUpdate.readHash objects hash = .ok code)
    (preimageRead : addressPreimage objects deployer salt = .ok preimage)
    (argsRead : GuestObjects.readVector objects (GuestObjects.canonicalObjectWord args) = .ok arguments) :
    decode objects ⟨"l", "e", typeIndex⟩ #[.i64 deployer, .i64 hash, .i64 salt, .i64 args] =
      .ok ⟨preimage, .wasm code, arguments⟩ := by
  simp [decode, operation, decodeOp, hashRead, preimageRead, readConstructorArgs, argsRead,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem decode_external_ref (objects : Table) (deployer owner tag salt args : Word)
    (preimage : ContractId.Preimage) (reference : ContractTtl.RefKey) (arguments : List RuntimeVal)
    (refRead : GuestExecutableUpdate.readReference objects owner tag = .ok reference)
    (preimageRead : addressPreimage objects deployer salt = .ok preimage)
    (argsRead : GuestObjects.readVector objects (GuestObjects.canonicalObjectWord args) = .ok arguments) :
    decode objects ⟨"l", "i", typeIndex⟩ #[.i64 deployer, .i64 owner, .i64 tag, .i64 salt, .i64 args] =
      .ok ⟨preimage, .externalRef reference, arguments⟩ := by
  simp [decode, operation, decodeOp, refRead, preimageRead, readConstructorArgs, argsRead,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

end SorobanLean.Host.ContractCreation
