import SorobanLean.Host.ContractTtl
import SorobanLean.Host.GuestStorage
import SorobanLean.Host.Sha256
import SorobanLean.Wasm.Contract
import SorobanLean.Wasm.VM

namespace SorobanLean.Host.WasmUpload

open SorobanLean.Wasm

def codeHash (bytes : ByteArray) : ContractTtl.Hash :=
  BitVec.ofNat 256 (Int256Codec.bigEndianNat (Sha256.digest bytes))

private def linkTrap : Trap → Trap
  | .typeMismatch | .badIndex => .hostError 1 6
  | trap => trap

private def instanceTrap : Trap → Trap
  | .memory _ => .hostError 1 1
  | .invalidModule | .badIndex | .noMemory | .noTable => .hostError 1 6
  | trap => trap

def checkExports (module : Module) : Except Trap Unit := do
  for entry in module.exports do
    if entry.kind = .func then
      let signature ← (VM.functionType module entry.index).mapError linkTrap
      -- FuncType represents at most one result, as required by this Wasm profile.
      if signature.params.size > 32 then throw (.hostError 1 2)

/-- Upload checks an export's signature, metadata, import links, and VM
instantiation even when the code hash is already present. The supplied linker
decides which host imports are supported by the execution environment. -/
def validate (link : Module → Except Trap Unit) (protocol : UInt32) (bytes : ByteArray) :
    Except Trap (Contract.Loaded bytes protocol) := do
  if bytes.size ≥ 2^32 then throw (.hostError 8 5)
  match decoded : Binary.decode bytes with
  | .error _ => throw (.hostError 1 6)
  | .ok core =>
    match validated : Validate.validate core with
    | .error _ => throw (.hostError 1 6)
    | .ok () => do
      checkExports core
      match compatible : SorobanMeta.check core protocol with
      | .error cause => throw (.hostError cause.scError.1 cause.scError.2)
      | .ok interfaceVersion => do
        (link core).mapError linkTrap
        let _ ← (VM.instantiate core).mapError instanceTrap
        return { core, interfaceVersion, decoded, validated, compatible }

theorem validate_export_error (link : Module → Except Trap Unit) (protocol : UInt32)
    (bytes : ByteArray) (core : Module) (trap : Trap) (sizeOk : bytes.size < 2^32)
    (decoded : Binary.decode bytes = .ok core) (validated : Validate.validate core = .ok ())
    (failed : checkExports core = .error trap) :
    validate link protocol bytes = .error trap := by
  simp only [validate, Nat.not_le_of_lt sizeOk, ↓reduceIte, Bind.bind, Except.bind]
  split
  · rename_i error actual
    rw [decoded] at actual
    cases actual
  · rename_i parsed actual
    have sameCore := Except.ok.inj (actual.symm.trans decoded)
    subst parsed
    split
    · rename_i error actual
      rw [validated] at actual
      cases actual
    · rw [failed]

/-- The code entry's metering cost extension is outside this byte-and-TTL model. -/
def upload (link : Module → Except Trap Unit) (protocol : UInt32) (ctx : ContractTtl.Context)
    (state : ContractTtl.State) (bytes : ByteArray) :
    Except Trap (ContractTtl.Hash × ContractTtl.State) := do
  let _ ← validate link protocol bytes
  let hash := codeHash bytes
  let present ← (Storage.hasContractData ctx state .persistent (.code hash)).mapError
    GuestStorage.errorTrap
  if present then return (hash, state)
  let next ← (Storage.putContractData ctx state .persistent (.code hash) (.wasmBytes bytes)).mapError
    GuestStorage.errorTrap
  return (hash, next)

theorem upload_invalid (link : Module → Except Trap Unit) (protocol : UInt32)
    (ctx : ContractTtl.Context) (state : ContractTtl.State) (bytes : ByteArray) (trap : Trap)
    (invalid : validate link protocol bytes = .error trap) :
    upload link protocol ctx state bytes = .error trap := by
  simp [upload, invalid, Bind.bind, Except.bind]

theorem upload_reuses_code (link : Module → Except Trap Unit) (protocol : UInt32)
    (ctx : ContractTtl.Context) (state : ContractTtl.State) (bytes : ByteArray)
    (loaded : Contract.Loaded bytes protocol) (valid : validate link protocol bytes = .ok loaded)
    (present : Storage.hasContractData ctx state .persistent (.code (codeHash bytes)) = .ok true) :
    upload link protocol ctx state bytes = .ok (codeHash bytes, state) := by
  simp [upload, valid, present, Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure]

theorem upload_new_code (link : Module → Except Trap Unit) (protocol : UInt32)
    (ctx : ContractTtl.Context) (state : ContractTtl.State) (bytes : ByteArray)
    (loaded : Contract.Loaded bytes protocol) (valid : validate link protocol bytes = .ok loaded)
    (missing : state (ContractTtl.slot (.code (codeHash bytes))) = none)
    (writable : Storage.enforce ctx (ContractTtl.slot (.code (codeHash bytes))) .readWrite = .ok ()) :
    upload link protocol ctx state bytes = .ok (codeHash bytes,
      Storage.updateSlot state (ContractTtl.slot (.code (codeHash bytes)))
        (some ⟨.wasmBytes bytes, some ctx.persistentMinLiveUntil⟩)) := by
  have readable := Storage.enforce_read_of_write _ _ writable
  simp [upload, valid, Storage.hasContractData, Storage.valueAt,
    Storage.put_contract_data_spec, Storage.Context.ttlForNewEntry, missing, writable, readable,
    Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure]

theorem upload_success_effect (link : Module → Except Trap Unit) (protocol : UInt32)
    (ctx : ContractTtl.Context) (state next : ContractTtl.State) (bytes : ByteArray)
    (hash : ContractTtl.Hash) (success : upload link protocol ctx state bytes = .ok (hash, next)) :
    hash = codeHash bytes ∧
    (∀ other, other ≠ ContractTtl.slot (.code hash) → next other = state other) := by
  cases checked : validate link protocol bytes with
  | error trap => simp [upload, checked, Bind.bind, Except.bind] at success
  | ok loaded =>
    cases found : Storage.hasContractData ctx state .persistent (.code (codeHash bytes)) with
    | error cause =>
      simp [upload, checked, found, Bind.bind, Except.bind, Except.mapError] at success
    | ok present =>
      cases present
      · cases wrote : Storage.putContractData ctx state .persistent (.code (codeHash bytes))
          (.wasmBytes bytes) with
        | error cause =>
          simp [upload, checked, found, wrote, Bind.bind, Except.bind, Except.mapError] at success
        | ok updated =>
          simp [upload, checked, found, wrote, Bind.bind, Except.bind, Except.mapError,
            Pure.pure, Except.pure] at success
          rcases success with ⟨rfl, rfl⟩
          exact ⟨rfl, (Storage.put_contract_data_effect _ _ _ _ _ _ wrote).2.2⟩
      · simp [upload, checked, found, Bind.bind, Except.bind, Except.mapError,
          Pure.pure, Except.pure] at success
        rcases success with ⟨rfl, rfl⟩
        exact ⟨rfl, fun _ _ => rfl⟩

end SorobanLean.Host.WasmUpload
