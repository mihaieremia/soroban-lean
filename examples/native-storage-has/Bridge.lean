import NativeStorageHas.Code.Funs
import SorobanLean.Host.Storage

namespace NativeStorageHas.Bridge

open Aeneas.Std NativeStorageHas.Code
open Code.storage (AccessType Footprint Storage)
open Code.host (Host)
open Code.host.error (HostError)
open Code.stellar_xdr.generated.ledger_key (LedgerKey)

abbrev RustResult (T : Type) := core.result.Result T HostError
abbrev Entry := Code.host.ledger_entry.LazyLedgerEntry × Option U32

def footprintError : HostError := ⟨3, 5⟩
def internalError : HostError := ⟨3, 7⟩

private def access : AccessType → SorobanLean.Host.Storage.Access
  | .ReadOnly => .readOnly
  | .ReadWrite => .readWrite

def permit (declared : RustResult (Option AccessType)) (requested : AccessType) : RustResult Unit :=
  match declared with
  | .Err error => .Err error
  | .Ok existing =>
    if (access requested).permits (existing.map access) then .Ok () else .Err footprintError

/-- Either declared access permits an enforcing-mode presence read. -/
theorem permit_read_on_declared (entry : AccessType) :
    permit (.Ok (some entry)) .ReadOnly = .Ok () := by
  cases entry <;> rfl

def supported : LedgerKey → Bool
  | .Account _ | .Trustline _ | .ContractData _ | .ContractCode _ => true
  | _ => false

def checkSlot (slot : RustResult (Option (Option Entry))) : RustResult (Option Entry) :=
  match slot with
  | .Err error => .Err error
  | .Ok none => .Err internalError
  | .Ok (some entry) => .Ok entry

def lookup (storage : Storage) (key : LedgerKey) : Result (RustResult (Option Entry)) :=
  if supported key then do
    let declaration ← storage.footprint
    match permit declaration .ReadOnly with
    | .Err error => .ok (.Err error)
    | .Ok () => do
      let entry ← storage.map
      .ok (checkSlot entry)
  else .ok (.Err internalError)

def has (storage : Storage) (key : LedgerKey) (host : Host) (original : Option U64) :
    Result (RustResult Bool) := do
  let observed ← lookup storage key
  match observed with
  | .Ok entry => .ok (.Ok entry.isSome)
  | .Err error => do
    let reported ← host.decorate error original
    .ok (.Err reported)

private theorem storageErrorEncoding (code : Code.stellar_xdr.generated.sc_error_code.ScErrorCode) :
    Code.host.error.HostError.Insts.CoreConvertFrom.from
      soroban_env_common.error.Error.Insts.CoreConvertFromPairScErrorTypeScErrorCode
      (.Storage, code) = .ok ⟨3, UInt32.ofNat (read_discriminant code).val.toNat⟩ := by
  simp [Code.host.error.HostError.Insts.CoreConvertFrom.from,
    soroban_env_common.error.Error.Insts.CoreConvertFromPairScErrorTypeScErrorCode.from]
  rfl

theorem enforce_access_matches (footprint : Footprint) (key : LedgerKey) (requested : AccessType)
    (meter : Code.budget.Budget) :
    Code.storage.Footprint.enforce_access footprint key requested meter =
      Aeneas.Std.bind footprint (fun declared => .ok (permit declared requested, footprint)) := by
  unfold Code.storage.Footprint.enforce_access
  change Aeneas.Std.bind footprint _ = _
  apply congrArg (Aeneas.Std.bind footprint)
  funext declaration
  cases declaration with
  | Err error =>
    simp [permit, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.IntoFrom.into, bind_ok]
  | Ok entry => cases entry with
    | none => cases requested <;> simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.convert.IntoFrom.into, storageErrorEncoding, permit, access,
        SorobanLean.Host.Storage.Access.permits, footprintError] <;> rfl
    | some value =>
      cases value <;> cases requested <;>
        simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.convert.IntoFrom.into,
          storageErrorEncoding, permit, access, SorobanLean.Host.Storage.Access.permits, footprintError]
      rfl

theorem supported_key_matches (key : LedgerKey) :
    Code.storage.Storage.check_supported_ledger_key_type key =
      .ok (if supported key then .Ok () else .Err internalError) := by
  cases key <;> simp [Code.storage.Storage.check_supported_ledger_key_type,
    supported, core.convert.IntoFrom.into, storageErrorEncoding, internalError, bind_ok] <;> rfl

theorem prepare_read_matches (storage : Storage) (key : LedgerKey) (host : Host) :
    Code.storage.Storage.prepare_read_only_access storage key host =
      Aeneas.Std.bind storage.footprint (fun declared => .ok (permit declared .ReadOnly, storage)) := by
  simp only [Code.storage.Storage.prepare_read_only_access, Code.host.Host.budget_ref, bind_ok,
    enforce_access_matches, Aeneas.Std.bind_assoc]
  apply congrArg (Aeneas.Std.bind storage.footprint)
  funext declaration
  cases permit declaration .ReadOnly with
  | Ok result =>
    cases result
    simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok]

/-- The actual shared lookup retains its Storage writeback on all Rust results.
    An absent slot and a slot containing no entry have different results. -/
theorem lookup_matches (storage : Storage) (key : LedgerKey) (host : Host) :
    Code.storage.Storage.try_get_host_ledger_entry storage key host =
      Aeneas.Std.bind (lookup storage key) (fun result => .ok (result, storage)) := by
  unfold Code.storage.Storage.try_get_host_ledger_entry lookup
  simp only [alloc.rc.Rc.Insts.CoreOpsDerefDeref.deref, bind_ok, supported_key_matches]
  by_cases valid : supported key
  · simp only [ite_eq_left valid, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      prepare_read_matches, Aeneas.Std.bind_assoc]
    apply congrArg (Aeneas.Std.bind storage.footprint)
    funext declaration
    cases permit declaration .ReadOnly with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.IntoFrom.into, bind_ok]
    | Ok success =>
      cases success
      simp only [bind_ok, Code.host.Host.budget_ref, Code.host.metered_map.MeteredOrdMap.get,
        Aeneas.Std.bind_assoc]
      simp [bind_ok]
      apply congrArg (Aeneas.Std.bind storage.map)
      funext entry
      cases entry with
      | Err error =>
        simp [checkSlot, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok]
      | Ok slot => cases slot with
        | none =>
          simp [checkSlot, storageErrorEncoding, internalError, bind_ok]
          rfl
        | some value => cases value <;>
            simp [checkSlot, core.option.Option.Insts.CoreCloneClone.clone, BuiltinClone, bind_ok]
  · simp [ite_eq_right valid, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.IntoFrom.into, bind_ok]

theorem has_matches (storage : Storage) (key : LedgerKey) (host : Host) (original : Option U64) :
    Code.storage.Storage.has storage key host original =
      Aeneas.Std.bind (has storage key host original) (fun result => .ok (result, storage)) := by
  unfold Code.storage.Storage.has has
  simp only [lookup_matches, Aeneas.Std.bind_assoc]
  apply congrArg (Aeneas.Std.bind (lookup storage key))
  funext result
  cases result with
  | Ok value =>
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.option.Option.is_some, bind_ok]
  | Err error =>
    simp [core.result.Result.map_err,
      Code.storage.Storage.has.closure.Insts.CoreOpsFunctionFnOnceTupleHostErrorHostError.call_once,
      alloc.rc.Rc.Insts.CoreConvertAsRef.as_ref, Code.storage.Host.decorate_storage_error,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      bind_ok, Aeneas.Std.bind_assoc]
    change Aeneas.Std.bind (Aeneas.Std.bind (host.decorate error original) _) _ = _
    rw [Aeneas.Std.bind_assoc]
    apply congrArg (Aeneas.Std.bind (host.decorate error original))
    funext decorated
    simp [bind_ok]

theorem denied_before_map (storage : Storage) (key : LedgerKey) (host : Host) (original : Option U64)
    (valid : supported key = true) (undeclared : storage.footprint = .ok (.Ok none)) :
    Code.storage.Storage.has storage key host original =
      Aeneas.Std.bind (host.decorate footprintError original) (fun error => .ok (.Err error, storage)) := by
  simp [has_matches, has, lookup, valid, undeclared, permit, SorobanLean.Host.Storage.Access.permits,
    bind_ok, Aeneas.Std.bind_assoc]

theorem initialized_slot (storage : Storage) (key : LedgerKey) (host : Host) (original : Option U64)
    (permission : AccessType) (entry : Option Entry)
    (valid : supported key = true) (declared : storage.footprint = .ok (.Ok (some permission)))
    (loaded : storage.map = .ok (.Ok (some entry))) :
    Code.storage.Storage.has storage key host original = .ok (.Ok entry.isSome, storage) := by
  cases permission <;>
    simp [has_matches, has, lookup, valid, declared, loaded, permit, access, checkSlot,
      SorobanLean.Host.Storage.Access.permits, bind_ok]

theorem missing_slot_is_internal_error (storage : Storage) (key : LedgerKey) (host : Host)
    (original : Option U64) (permission : AccessType) (valid : supported key = true)
    (declared : storage.footprint = .ok (.Ok (some permission))) (missing : storage.map = .ok (.Ok none)) :
    Code.storage.Storage.has storage key host original =
      Aeneas.Std.bind (host.decorate internalError original) (fun error => .ok (.Err error, storage)) := by
  cases permission <;>
    simp [has_matches, has, lookup, valid, declared, missing, permit, access, checkSlot,
      SorobanLean.Host.Storage.Access.permits, bind_ok, Aeneas.Std.bind_assoc]

open Code.stellar_xdr.generated.contract_data_durability (ContractDataDurability)
open Code.stellar_xdr.generated.sc_address (ScAddress)

def bindHost {A B : Type} (operation : HostCall A) (next : A → HostCall B) : HostCall B := do
  let result ← operation
  match result with
  | .Ok value => next value
  | .Err error => .ok (.Err error)

def contractDataKey (contract : ScAddress) (key : ByteArray) (durability : ContractDataDurability) :
    LedgerKey := .ContractData ⟨contract, key, durability⟩

def allocateKey (env : Host) (key : LedgerKey) : HostCall LedgerKey :=
  bindHost env.budget.keyAllocation fun _ => .ok (.Ok key)

def storageKey (env : Host) (value : U64) (durability : ContractDataDurability) : HostCall LedgerKey :=
  bindHost (env.toStorageScVal value) fun key =>
    bindHost env.currentContractId fun contract =>
      allocateKey env (contractDataKey (.Contract contract) key durability)

theorem storage_key_for_address_matches (env : Host) (contract : ScAddress) (key : ByteArray)
    (durability : ContractDataDurability) :
    Code.host.conversion.Host.storage_key_for_address env contract key durability =
      allocateKey env (contractDataKey contract key durability) := by
  simp [Code.host.conversion.Host.storage_key_for_address, allocateKey, contractDataKey, bindHost,
    Code.alloc.rc.Rc.Insts.Soroban_env_hostHostMetered_cloneMeteredAlloc.metered_new,
    Code.Shared0Host.Insts.Soroban_env_hostBudgetAsBudget.as_budget, bind_ok]
  apply congrArg (Aeneas.Std.bind env.budget.keyAllocation)
  funext result
  cases result with
  | Ok success => cases success; rfl
  | Err _ => rfl

theorem storage_key_from_scval_matches (env : Host) (key : ByteArray)
    (durability : ContractDataDurability) :
    Code.host.conversion.Host.storage_key_from_scval env key durability =
      bindHost env.currentContractId (fun contract =>
        allocateKey env (contractDataKey (.Contract contract) key durability)) := by
  simp only [Code.host.conversion.Host.storage_key_from_scval, bindHost,
    Code.host.frame.Host.get_current_contract_id_internal]
  apply congrArg (Aeneas.Std.bind env.currentContractId)
  funext result
  cases result <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      storage_key_for_address_matches, bind_ok]

theorem storage_key_from_val_matches (env : Host) (value : U64)
    (durability : ContractDataDurability) :
    Code.host.conversion.Host.storage_key_from_val env value durability =
      storageKey env value durability := by
  simp only [Code.host.conversion.Host.storage_key_from_val, storageKey, bindHost,
    Code.host.conversion.Host.from_host_val_for_storage]
  apply congrArg (Aeneas.Std.bind (env.toStorageScVal value))
  funext result
  cases result <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      storage_key_from_scval_matches, bind_ok, bindHost]

theorem durable_key_then_has_matches (env : Host) (storage : Storage) (value : U64)
    (durability : ContractDataDurability) :
    bindHost (Code.host.conversion.Host.storage_key_from_val env value durability) (fun key =>
      Aeneas.Std.bind (Code.storage.Storage.has storage key env (some value))
        (fun result => .ok result.1)) =
    bindHost (storageKey env value durability) (fun key => has storage key env (some value)) := by
  rw [storage_key_from_val_matches]
  unfold bindHost
  apply congrArg (Aeneas.Std.bind (storageKey env value durability))
  funext result
  cases result with
  | Err _ => rfl
  | Ok key =>
    change Aeneas.Std.bind (Code.storage.Storage.has storage key env (some value))
      (fun result => .ok result.1) = has storage key env (some value)
    rw [has_matches, Aeneas.Std.bind_assoc]
    simp [bind_ok, Aeneas.Std.bind_pure]

open Code.host.frame (Context)
open Code.storage (InstanceStorageMap)

def contextError : HostError := ⟨2, 7⟩

abbrev ContextStack := core.cell.RefCell (alloc.vec.Vec Context)

/-- Track the top-frame writeback and release the projected mutable
borrow on both the successful and HostError callback paths. -/
def applyContextStack {T : Type} (stack : ContextStack)
    (read : Context → Result (RustResult T × Context)) :
    Result (RustResult T × ContextStack) := do
  let (borrowed, _) ← core.cell.RefCell.try_borrow_mut stack
  match borrowed with
  | .Err _ => .ok (.Err contextError, stack)
  | .Ok guard =>
    let (slice, rebuild) := alloc.vec.Vec.deref_mut guard
    let (top, writeTop) ← core.slice.Slice.last_mut slice
    match top with
    | none => .ok (.Err contextError, stack)
    | some context =>
      let (response, updated) ← read context
      .ok (response, { stack with contents := rebuild (writeTop (some updated)) })

theorem context_stack_apply_matches {F T : Type}
    (callback : core.ops.function.FnOnce F Context (RustResult T × Context))
    (env : Host) (stack : ContextStack) (payload : F) :
    Code.host.frame.Host.native_with_current_context_mut callback env stack payload =
      Aeneas.Std.bind (applyContextStack stack (callback.call_once payload))
        (fun outcome => .ok outcome.1) := by
  unfold Code.host.frame.Host.native_with_current_context_mut applyContextStack
  by_cases available : stack.borrowCount = 0
  · cases top : stack.contents.slice.val.getLast? <;>
      simp [core.cell.RefCell.try_borrow_mut, available, bind_ok,
        core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut,
        core.slice.Slice.last_mut, top, core.mem.drop, Code.host.error.Host.err, contextError, lift]
    · decide
    · rename_i selected
      apply congrArg (Aeneas.Std.bind (callback.call_once payload selected))
      funext outcome
      cases outcome
      simp [bind_ok]
  · simp [core.cell.RefCell.try_borrow_mut, available, bind_ok, Code.host.error.Host.err, contextError, lift]
    decide

theorem context_stack_writes_only_top {T : Type} {response : RustResult T}
    {earlier : List Context} {top updated : Context} (stack : ContextStack)
    (read : Context → Result (RustResult T × Context))
    (available : stack.borrowCount = 0) (frames : stack.contents.val = earlier ++ [top])
    (ran : read top = .ok (response, updated)) :
    ∃ next, applyContextStack stack read = .ok (response, next) ∧
      next.borrowCount = 0 ∧ next.contents.val = earlier ++ [updated] := by
  unfold applyContextStack
  change stack.contents.slice.val = earlier ++ [top] at frames
  simp [core.cell.RefCell.try_borrow_mut, available, bind_ok,
    alloc.vec.Vec.deref_mut, core.slice.Slice.last_mut, frames, ran]
  exact Slice.from_val _ _

def initializeInstance (env : Host) (ctx : Context) : Result (RustResult Unit × Context) :=
  match ctx.storage, ctx.frame with
  | some _, _ => .ok (.Ok (), ctx)
  | none, none => .ok (.Err contextError, ctx)
  | none, some instanceBytes => do
    let decoded ← env.decodeInstance instanceBytes
    match decoded with
    | .Ok values => .ok (.Ok (), { ctx with storage := some ⟨values, false⟩ })
    | .Err error => .ok (.Err error, ctx)

def readInstance {T : Type} (env : Host) (ctx : Context)
    (read : InstanceStorageMap → HostCall T) : Result (RustResult T × Context) := do
  let (prepared, updated) ← initializeInstance env ctx
  match prepared with
  | .Err error => .ok (.Err error, updated)
  | .Ok () =>
    match updated.storage with
    | none => .ok (.Err contextError, updated)
    | some values => do
      let outcome ← read values
      .ok (outcome, updated)

theorem initialize_instance_matches (env : Host) (ctx : Context) :
    Code.host.frame.Host.maybe_init_instance_storage env ctx = initializeInstance env ctx := by
  cases cached : ctx.storage with
  | some values =>
    simp [Code.host.frame.Host.maybe_init_instance_storage, initializeInstance, cached,
      core.option.Option.is_some]
  | none =>
    cases frame : ctx.frame with
    | none =>
      simp [Code.host.frame.Host.maybe_init_instance_storage, initializeInstance, cached, frame,
        Code.host.frame.Frame.instance, core.option.Option.is_some, lift,
        Code.host.error.Host.err, contextError, bind_ok]
      exact ⟨rfl, rfl⟩
    | some instanceBytes =>
      simp [Code.host.frame.Host.maybe_init_instance_storage, initializeInstance, cached, frame,
        Code.host.frame.Frame.instance, core.option.Option.is_some,
        Code.storage.InstanceStorageMap.from_instance_xdr]
      apply congrArg (Aeneas.Std.bind (env.decodeInstance instanceBytes))
      funext decoded
      cases decoded <;>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok]

theorem instance_read_callback_matches {F T : Type}
    (f : core.ops.function.FnOnce F InstanceStorageMap (RustResult T))
    (env : Host) (payload : F) (ctx : Context) :
    Code.host.data_helper.Host.with_instance_storage.closure.Insts.CoreOpsFunctionFnOnceTupleMut1ContextResultUHostError.call_once
        f (env, payload) ctx = readInstance env ctx (f.call_once payload) := by
  unfold Code.host.data_helper.Host.with_instance_storage.closure.Insts.CoreOpsFunctionFnOnceTupleMut1ContextResultUHostError.call_once
    readInstance
  change Aeneas.Std.bind (Code.host.frame.Host.maybe_init_instance_storage env ctx) _ = _
  rw [initialize_instance_matches]
  apply congrArg (Aeneas.Std.bind (initializeInstance env ctx))
  funext initialized
  rcases initialized with ⟨result, updated⟩
  cases result with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok]
  | Ok prepared =>
    cases prepared
    cases cached : updated.storage <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch, cached, core.option.Option.as_ref,
        core.option.Option.ok_or_else, lift, Code.host.error.Host.err, contextError, bind_ok,
        Code.host.data_helper.Host.with_instance_storage.closure.closure.Insts.CoreOpsFunctionFnOnceTupleHostError.call_once,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨rfl, rfl⟩

theorem with_instance_storage_matches {F T : Type}
    (f : core.ops.function.FnOnce F InstanceStorageMap (RustResult T)) (env : Host) (payload : F) :
    Code.host.data_helper.Host.with_instance_storage f env payload =
      bindHost env.currentContext (fun input =>
        Aeneas.Std.bind (readInstance env (Code.contextOfInput input) (f.call_once payload))
          (fun output => .ok output.1)) := by
  simp only [Code.host.data_helper.Host.with_instance_storage,
    Code.host.frame.Host.with_current_context_mut, bindHost]
  apply congrArg (Aeneas.Std.bind env.currentContext)
  funext acquired
  cases acquired with
  | Err _ => rfl
  | Ok input =>
    change Aeneas.Std.bind
      (Code.host.data_helper.Host.with_instance_storage.closure.Insts.CoreOpsFunctionFnOnceTupleMut1ContextResultUHostError.call_once
        f (env, payload) (Code.contextOfInput input)) _ = _
    rw [instance_read_callback_matches]

def presenceFromLookup (lookup : HostCall (Option U64)) : HostCall Bool :=
  bindHost lookup fun value => .ok (.Ok value.isSome)

abbrev instancePresenceClosure :=
  Code.host.Host.native_has_contract_data.closure.Insts.CoreOpsFunctionFnOnceTupleShared2InstanceStorageMapResultBoolHostError

theorem instance_presence_kernel_matches (env : Host) (key : U64) (values : InstanceStorageMap) :
    instancePresenceClosure.call_once (key, env) values = presenceFromLookup values.map := by
  unfold instancePresenceClosure
    Code.host.Host.native_has_contract_data.closure.Insts.CoreOpsFunctionFnOnceTupleShared2InstanceStorageMapResultBoolHostError
    Code.host.Host.native_has_contract_data.closure.Insts.CoreOpsFunctionFnOnceTupleShared2InstanceStorageMapResultBoolHostError.call_once
    Code.host.native_instance_storage_lookup presenceFromLookup bindHost
  change Aeneas.Std.bind values.map _ = _
  apply congrArg (Aeneas.Std.bind values.map)
  funext lookup
  cases lookup <;>
    simp [bind_ok, core.option.Option.is_some, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

def instancePresence (env : Host) : HostCall Bool :=
  bindHost env.currentContext fun input =>
    Aeneas.Std.bind (readInstance env (Code.contextOfInput input)
      (fun values => presenceFromLookup values.map)) (fun output => .ok output.1)

theorem instance_presence_matches (env : Host) (key : U64) :
    Code.host.data_helper.Host.with_instance_storage instancePresenceClosure env (key, env) =
      instancePresence env := by
  refine (with_instance_storage_matches instancePresenceClosure env (key, env)).trans ?_
  unfold instancePresence
  have callback : instancePresenceClosure.call_once (key, env) =
      fun values => presenceFromLookup values.map := by
    funext values
    exact instance_presence_kernel_matches env key values
  rw [callback]

def valueFromLookup (lookup : HostCall (Option U64)) : HostCall U64 :=
  bindHost lookup fun value => .ok (match value with
    | none => .Err ⟨3, 3⟩
    | some word => .Ok word)

abbrev instanceValueClosure :=
  Code.host.Host.native_get_instance_data.closure.Insts.CoreOpsFunctionFnOnceTupleShared2InstanceStorageMapResultValHostError

theorem instance_value_kernel_matches (env : Host) (key : U64) (values : InstanceStorageMap) :
    instanceValueClosure.call_once (key, env) values = valueFromLookup values.map := by
  unfold instanceValueClosure
    Code.host.Host.native_get_instance_data.closure.Insts.CoreOpsFunctionFnOnceTupleShared2InstanceStorageMapResultValHostError
    Code.host.Host.native_get_instance_data.closure.Insts.CoreOpsFunctionFnOnceTupleShared2InstanceStorageMapResultValHostError.call_once
    Code.host.native_instance_storage_lookup valueFromLookup bindHost
  change Aeneas.Std.bind values.map _ = _
  apply congrArg (Aeneas.Std.bind values.map)
  funext lookup
  cases lookup with
  | Err error =>
    simp [bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok value =>
    cases value <;>
      simp [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.ok_or_else,
        core.result.ResultShared0TE.copied,
        Code.host.Host.native_get_instance_data.closure.closure.Insts.CoreOpsFunctionFnOnceTupleHostError.call_once,
        Code.host.error.Host.err, lift]
    decide

def instanceValue (env : Host) : HostCall U64 :=
  bindHost env.currentContext fun input =>
    Aeneas.Std.bind (readInstance env (Code.contextOfInput input)
      (fun values => valueFromLookup values.map)) (fun output => .ok output.1)

theorem instance_get_matches (env : Host) (key : U64) :
    Code.host.Host.native_get_instance_data env key = instanceValue env := by
  unfold Code.host.Host.native_get_instance_data
  refine (with_instance_storage_matches instanceValueClosure env (key, env)).trans ?_
  unfold instanceValue
  have callback : instanceValueClosure.call_once (key, env) =
      fun values => valueFromLookup values.map := by
    funext values
    exact instance_value_kernel_matches env key values
  rw [callback]

open Code.soroban_env_common.storage_type (StorageType)

abbrev Caller := Code.soroban_env_common.vmcaller_env.VmCaller Host
abbrev PresenceOutput := RustResult U64 × Caller × (Caller → Caller)

def durablePresence (env : Host) (key : U64) (durability : ContractDataDurability) : HostCall Bool :=
  bindHost (storageKey env key durability) fun ledgerKey =>
    bindHost env.durableStorage fun input =>
      has (Code.storageOfInput input) ledgerKey env (some key)

def importPresence (env : Host) (key : U64) : StorageType → HostCall Bool
  | .Temporary => durablePresence env key .Temporary
  | .Persistent => durablePresence env key .Persistent
  | .Instance => instancePresence env

def packPresence (caller : Caller) (verdict : RustResult Bool) : Result PresenceOutput :=
  match verdict with
  | .Ok found => .ok (.Ok (if found then 1#u64 else 0#u64), caller, fun value => value)
  | .Err error => .ok (.Err error, caller, fun value => value)

private theorem shift_zero_tag : (0#u64 <<< 8#usize) = Result.ok 0#u64 := rfl

theorem bool_val_matches (found : Bool) :
    Code.soroban_env_common.val.Val.from_bool found = .ok (if found then 1#u64 else 0#u64) := by
  cases found <;>
    simp only [Code.soroban_env_common.val.Val.from_bool,
      Code.soroban_env_common.val.Val.from_body_and_tag,
      Code.soroban_env_common.val.TAG_BITS, shift_zero_tag,
      Bool.false_eq_true, ite_false, ite_true, bind_ok, lift] <;> rfl

set_option maxHeartbeats 1000000 in
theorem presence_import_matches (env : Host) (caller : Caller) (key : U64) (target : StorageType) :
    Code.host.Host.native_has_contract_data env caller key target =
      Aeneas.Std.bind (importPresence env key target) (packPresence caller) := by
  cases target
  case Instance =>
    simp only [Code.host.Host.native_has_contract_data, importPresence, instance_presence_matches]
    apply congrArg (Aeneas.Std.bind (instancePresence env))
    funext presence
    cases presence <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        bool_val_matches, packPresence, bind_ok]
  case Temporary | Persistent =>
    simp only [Code.host.Host.native_has_contract_data, importPresence, durablePresence,
      Code.stellar_xdr.generated.contract_data_durability.ContractDataDurability.Insts.CoreConvertTryFromStorageTypeError.try_from,
      storage_key_from_val_matches, core.result.Result.Insts.CoreOpsTry.branch,
      bindHost, bind_ok, Aeneas.Std.bind_assoc]
    apply congrArg (Aeneas.Std.bind _)
    funext converted
    cases converted with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        packPresence, bind_ok]
    | Ok ledgerKey =>
      simp [Code.host.Host.try_borrow_storage_mut, bind_ok]
      apply congrArg (Aeneas.Std.bind env.durableStorage)
      funext acquired
      cases acquired with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          packPresence, bind_ok]
      | Ok input =>
        simp [core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut, has_matches, bind_ok]
        apply congrArg (Aeneas.Std.bind (has (Code.storageOfInput input) ledgerKey env (some key)))
        funext presence
        cases presence <;>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            bool_val_matches, packPresence, bind_ok]

end NativeStorageHas.Bridge
