import SorobanLean.Host.StorageFrame

/-!
Enforcing-mode TTL transitions over restored ledger entries. Contract IDs
and storage keys are decoded and admitted by the caller. The two views of
an executable reference share a deadline. Resource charges and restoration
are external. A successful extension stays tentative until its frame exits.
-/
namespace SorobanLean.Host.FrameTtl

open LedgerState

inductive Request where
  | data (dur : Storage.Durability) (key : RuntimeVal) (extension : ContractTtl.Extension)
  | contract (id : Auth.ContractId) (scope : ContractTtl.Scope) (extension : ContractTtl.Extension)

def dataUpdate (ctx : Context) (store : Store) (dur : Storage.Durability) (key : RuntimeVal) :
    ContractTtl.Extension → Except Storage.Error Store
  | .threshold threshold target =>
    Storage.extendContractDataTtl ctx.storage store ctx.time dur key threshold target
  | .limited target lo hi =>
    Storage.extendContractDataTtlV2 ctx.storage store ctx.time dur key target lo hi

def contractUpdate (ctx : Context) (refs : ContractTtl.State) (id : Auth.ContractId)
    (scope : ContractTtl.Scope) : ContractTtl.Extension → Except ContractTtl.Error ContractTtl.State
  | .threshold threshold target => match scope with
    | .instance => ContractTtl.extendInstance ctx.ttlContext refs ctx.time id threshold target
    | .code => ContractTtl.extendCode ctx.ttlContext refs ctx.time id threshold target
    | .both => ContractTtl.extendBoth ctx.ttlContext refs ctx.time id threshold target
  | .limited target lo hi => ContractTtl.extendV2 ctx.ttlContext refs ctx.time id scope target lo hi

/-- Reconcile the storage and executable reference views after success only. -/
def step (ctx : Context) (s : State) : Request → Except HostError State
  | .data dur key ext => do
    let store ← (dataUpdate ctx (projectStorage s.contractTtl s.store) dur key ext).mapError
      HostError.ofStorageError
    return { s with store, contractTtl := projectReferences store s.contractTtl }
  | .contract id scope ext => do
    let contractTtl ← (contractUpdate ctx (effectiveReferences s.store s.contractTtl) id scope ext).mapError
      HostError.ofContractTtlError
    return { s with contractTtl, store := projectStorage contractTtl s.store }

theorem step_both (ctx : Context) (s : State) (id : Auth.ContractId) (threshold target : UInt32) :
    step ctx s (.contract id .both (.threshold threshold target)) =
      extendInstanceTtl ctx s id threshold target := rfl

theorem step_v2 (ctx : Context) (s : State) (id : Auth.ContractId) (scope : ContractTtl.Scope)
    (target lo hi : UInt32) :
    step ctx s (.contract id scope (.limited target lo hi)) =
      extendInstanceTtlV2 ctx s id scope target lo hi := rfl

theorem data_preserves_values {ctx : Context} {s t : State} {dur : Storage.Durability}
    {key : RuntimeVal} {ext : ContractTtl.Extension}
    (ok : step ctx s (.data dur key ext) = .ok t) :
    ∀ slot, Storage.valueAt t.store slot =
      Storage.valueAt (projectStorage s.contractTtl s.store) slot := by
  rw [step] at ok
  obtain ⟨store, h, eq⟩ := successfulBind ok
  cases eq
  have updated := mapError_eq_ok h
  cases ext with
  | threshold => exact Storage.extend_contract_data_ttl_preserves_value _ _ _ _ _ _ _ _ updated
  | limited => exact Storage.extend_contract_data_ttl_v2_preserves_value _ _ _ _ _ _ _ _ _ updated

theorem contract_preserves_payloads {ctx : Context} {s t : State} {id : Auth.ContractId}
    {scope : ContractTtl.Scope} {ext : ContractTtl.Extension}
    (ok : step ctx s (.contract id scope ext) = .ok t) (slot : ContractTtl.Slot) :
    Storage.valueAt t.contractTtl slot =
      Storage.valueAt (effectiveReferences s.store s.contractTtl) slot := by
  rw [step] at ok
  obtain ⟨refs, h, eq⟩ := successfulBind ok
  cases eq
  have updated := mapError_eq_ok h
  cases ext with
  | limited => exact ContractTtl.extend_v2_preserves_payload _ _ _ _ _ _ _ _ _ _ updated
  | threshold th target =>
    cases scope with
    | both => exact ContractTtl.extend_both_preserves_payload _ _ _ _ _ _ _ _ updated
    | «instance» =>
      exact ContractTtl.extend_entry_preserves_payload _ _ _ _ (.instance id)
        (.threshold th target) _ updated
    | code => exact ContractTtl.extend_executable_preserves_payload _ _ _ _ _ (.threshold th target) _ updated

/-- A TTL change neither dirties nor clears the instance storage map. -/
def extend (request : Request) : StorageFrame.Action Unit := fun ctx dirty => {
  run := fun s => match step ctx s request with
    | .error e => (.error e, s)
    | .ok t => (.ok ((), dirty), t)
  effects := by
    intro s
    cases h : step ctx s request with
    | error => exact Dispatch.Effects.refl s
    | ok =>
      cases request <;> rw [step] at h <;>
        obtain ⟨_, _, eq⟩ := successfulBind h <;> cases eq <;> exact ⟨rfl, [], by simp⟩ }

theorem continue_after_extension (ctx : Context) (s t : State) (req : Request) (dirty : Bool)
    (body : StorageFrame.Action RuntimeVal) (ok : step ctx s req = .ok t) :
    ((extend req *> body) ctx dirty).run s = (body ctx dirty).run t := by
  change (Dispatch.Action.bind (extend req ctx dirty) (fun p => body ctx p.2)).run s = _
  simp [Dispatch.Action.bind, extend, ok]

theorem commit (ctx : Context) (s t : State) (req : Request)
    (ok : step ctx s req = .ok t) :
    StorageFrame.runTx ctx (extend req *> pure .void) s = (.ok .void, t) := by
  exact StorageFrame.commit ctx _ _ _ .void false
    (continue_after_extension ctx s t req false (pure .void) ok) rfl rfl

/-- Late failure, including a denied instance flush, rolls back the extension
and all subsequent writes to the original savepoint. -/
theorem rollback (ctx : Context) (s t u : State) (req : Request)
    (body : StorageFrame.Action RuntimeVal) (result : Except HostError (RuntimeVal × Bool))
    (e : HostError) (ok : step ctx s req = .ok t)
    (ran : (body ctx false).run t = (result, u))
    (failed : StorageFrame.exit ctx u result = .error e) :
    StorageFrame.runTx ctx (extend req *> body) s = (.error e, rollbackChild s u) := by
  exact StorageFrame.rollback ctx _ _ _ _ _
    ((continue_after_extension ctx s t req false body ok).trans ran) failed

theorem failed_extension (ctx : Context) (s : State) (req : Request)
    (body : StorageFrame.Action RuntimeVal) (e : HostError) (failed : step ctx s req = .error e) :
    StorageFrame.runTx ctx (extend req *> body) s = (.error e, rollbackChild s s) := by
  apply StorageFrame.rollback ctx _ _ _ (.error e) e _ rfl
  change (Dispatch.Action.bind (extend req ctx false) (fun p => body ctx p.2)).run s = _
  simp [Dispatch.Action.bind, extend, failed]

end SorobanLean.Host.FrameTtl
#assert_module_standard_axioms
