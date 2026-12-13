import SorobanLean.Host.Dispatch

/-!
Enforcing-mode contract frames over decoded, restored ledger entries. Instance
map slots in the tentative store carry the data, while the contract-instance
entry in ContractTtl carries the executable and lifetime. At successful exit
a modified map requires write access to that entry. This models the access
checks of persist_instance_storage, excluding metering and XDR conversion.
Use finish as a Dispatch registry handler or runTx for an already entered
frame. Internal self-reentry requires a separate pre-call flush.
-/
namespace SorobanLean.Host.StorageFrame

open LedgerState

abbrev Action := ReaderT Context (StateT Bool Dispatch.Action)

def getContractData (dur : Storage.Durability) (key : RuntimeVal) : Action RuntimeVal :=
  fun ctx dirty => do
    let value ← Dispatch.Action.read ctx dur key
    return (value, dirty)

def hasContractData (dur : Storage.Durability) (key : RuntimeVal) : Action Bool :=
  fun ctx dirty => {
    run := fun s =>
      let store := projectStorage s.contractTtl s.store
      let result := (Storage.hasContractData ctx.storage store dur key).mapError HostError.ofStorageError
      (result.map (·, dirty), s)
    effects := Dispatch.Effects.refl }

def putContractData (dur : Storage.Durability) (key value : RuntimeVal) : Action Unit :=
  fun ctx dirty => do
    Dispatch.Action.put ctx dur key value
    return ((), dirty || decide (dur = .instance))

def delContractData (dur : Storage.Durability) (key : RuntimeVal) : Action Unit :=
  fun ctx dirty => {
    run := fun s => match LedgerState.delContractData ctx s dur key with
      | .error e => (.error e, s)
      | .ok t => (.ok ((), dirty || decide (dur = .instance)), t)
    effects := by
      intro s
      cases h : LedgerState.delContractData ctx s dur key with
      | error => exact Dispatch.Effects.refl s
      | ok t =>
        obtain ⟨_, _, eq⟩ := successfulBind h
        cases eq
        exact ⟨rfl, [], by simp⟩ }

/-- store_contract_instance(None, Some(map), ...) reads before writing.
Without a prior instance there is no executable with which to create one. -/
def persist (ctx : Context) (s : State) (dirty : Bool) : Except HostError Unit := do
  unless dirty do return ()
  let slot := ContractTtl.slot (.instance ctx.contractId)
  (Storage.enforce ctx.ttlContext slot .readOnly).mapError HostError.ofStorageError
  match s.contractTtl slot with
  | none => throw (.hostError 2 7)
  | some ⟨.instance _, _⟩ =>
    (Storage.enforce ctx.ttlContext slot .readWrite).mapError HostError.ofStorageError
  | some _ => throw (.hostError 3 7)

def exit (ctx : Context) (s : State) (result : Except HostError (RuntimeVal × Bool)) :
    Except HostError RuntimeVal := do
  let (value, dirty) ← result
  let value ← Dispatch.exitResult (.ok value)
  persist ctx s dirty
  return value

def finish (ctx : Context) (body : Action RuntimeVal) : Dispatch.Action RuntimeVal where
  run s :=
    let (result, t) := (body ctx false).run s
    (exit ctx t result, t)
  effects s := (body ctx false).effects s

def runTx (ctx : Context) (body : Action RuntimeVal) (s : State) :=
  LedgerState.runTx (finish ctx body).toLedger s

theorem clean (ctx : Context) (s : State) : persist ctx s false = .ok () := rfl

theorem dirty_access (ctx : Context) (s : State) (exe : ContractTtl.Executable)
    (ttl : Option UInt32)
    (existsInstance : s.contractTtl (ContractTtl.slot (.instance ctx.contractId)) =
      some ⟨.instance exe, ttl⟩) :
    persist ctx s true =
      if ctx.ttlContext.footprint (ContractTtl.slot (.instance ctx.contractId)) = some .readWrite
      then .ok () else .error (.hostError 3 5) := by
  unfold persist
  cases h : ctx.ttlContext.footprint (ContractTtl.slot (.instance ctx.contractId)) with
  | none => simp [Storage.enforce, h, Storage.Access.permits, show (ContractTtl.slot (.instance ctx.contractId)).durability = .persistent from rfl] <;> rfl
  | some a =>
    cases a <;> simp [Storage.enforce, h, Storage.Access.permits, existsInstance,
      show (ContractTtl.slot (.instance ctx.contractId)).durability = .persistent from rfl] <;> rfl

theorem rollback (ctx : Context) (body : Action RuntimeVal) (s t : State)
    (result : Except HostError (RuntimeVal × Bool)) (e : HostError)
    (ran : (body ctx false).run s = (result, t)) (failed : exit ctx t result = .error e) :
    runTx ctx body s = (.error e, rollbackChild s t) := by
  simp [runTx, LedgerState.runTx, finish, Dispatch.Action.toLedger, ExceptT.run, ran, failed]

/-- All tentative ledger changes roll back together when the instance
footprint denies persistence, even after the body returned successfully. -/
theorem denied_rollback (ctx : Context) (body : Action RuntimeVal) (s t : State)
    (value : RuntimeVal) (exe : ContractTtl.Executable) (ttl : Option UInt32)
    (ran : (body ctx false).run s = (.ok (value, true), t))
    (valid : Dispatch.exitResult (.ok value) = .ok value)
    (existsInstance : t.contractTtl (ContractTtl.slot (.instance ctx.contractId)) =
      some ⟨.instance exe, ttl⟩)
    (denied : ctx.ttlContext.footprint (ContractTtl.slot (.instance ctx.contractId)) ≠
      some .readWrite) :
    runTx ctx body s = (.error (.hostError 3 5), rollbackChild s t) := by
  apply rollback ctx body s t _ _ ran
  simp [exit, valid, dirty_access ctx t exe ttl existsInstance, denied, bind, Except.bind]

theorem commit (ctx : Context) (body : Action RuntimeVal) (s t : State)
    (value : RuntimeVal) (dirty : Bool)
    (ran : (body ctx false).run s = (.ok (value, dirty), t))
    (valid : Dispatch.exitResult (.ok value) = .ok value)
    (allowed : persist ctx t dirty = .ok ()) :
    runTx ctx body s = (.ok value, t) := by
  have ok : exit ctx t (.ok (value, dirty)) = .ok value := by
    simp [exit, valid, allowed, bind, Except.bind, pure, Except.pure]
  simp [runTx, LedgerState.runTx, finish, Dispatch.Action.toLedger, ExceptT.run, ran, ok]

end SorobanLean.Host.StorageFrame
#assert_module_standard_axioms
