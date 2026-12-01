module
public import Aeneas
public import NativeStorageHas.Code.Types
@[expose] public section

open Aeneas.Std NativeStorageHas.Code

/-- Shared references are projected to their referents. Copying an Ok
referent or propagating an Err therefore preserves the projected result. -/
def core.result.ResultShared0TE.copied {T E : Type _} (_ : core.marker.Copy T)
    (result : core.result.Result T E) : Result (core.result.Result T E) :=
  .ok result

def core.cell.RefCell.try_borrow_mut {T : Type _} (cell : core.cell.RefCell T) :
    let Borrow := core.result.Result (core.cell.RefMut T) core.cell.BorrowMutError
    Result (Borrow × (Borrow → Unit)) :=
  .ok ((if cell.borrowCount = 0 then .Ok cell.contents else .Err ()), fun _ => ())

/-- Select the last slice element and expose only its mutable writeback. -/
def core.slice.Slice.last_mut {T : Type _} (slice : Slice T) :
    Result (Option T × (Option T → Slice T)) :=
  .ok (slice.val.getLast?, fun updated =>
    match slice.val.getLast?, updated with
    | some _, some value =>
      Slice.from (slice.val.set (slice.val.length - 1) value) (by simp)
    | _, _ => slice)

def core.mem.drop {T : Type _} (_ : T) : Result Unit := .ok ()

def core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut {T : Type _}
    (value : core.cell.RefMut T) :
    Result (T × (T → core.cell.RefMut T) × (core.cell.RefMut T → core.cell.RefMut T)) :=
  .ok (value, id, id)

def core.option.Option.Insts.CoreCloneClone.clone {T : Type _}
    (inst : core.clone.Clone T) : Option T → Result (Option T)
  | none => .ok none
  | some value => do
    let copied ← inst.clone value
    .ok (some copied)

def alloc.rc.Rc.Insts.CoreOpsDerefDeref.deref {T : Type _} (_ : Type _) (value : alloc.rc.Rc T) :
    Result T := .ok value

def alloc.rc.Rc.Insts.CoreCloneClone.clone {T A : Type _}
    (_ : core.alloc.AllocatorClone A) (value : alloc.rc.Rc T) : Result (alloc.rc.Rc T) := .ok value

def alloc.rc.Rc.Insts.CoreConvertAsRef.as_ref {T : Type _} (_ : Type _) (value : alloc.rc.Rc T) :
    Result T := .ok value

set_option linter.dupNamespace false in
def soroban_env_common.compare.CompareCRcClause0_Error.Blanket.compare
    {T C E : Type _} (inst : soroban_env_common.compare.Compare C T E)
    (ctx : C) (left right : alloc.rc.Rc T) : Result (core.result.Result Ordering E) :=
  inst.compare ctx left right

def soroban_env_common.error.Error.Insts.CoreConvertFromPairScErrorTypeScErrorCode.from
    (error : stellar_xdr.generated.sc_error_type.ScErrorType ×
      stellar_xdr.generated.sc_error_code.ScErrorCode) : Result soroban_env_common.error.Error :=
  .ok ⟨UInt32.ofNat (read_discriminant error.1).val.toNat,
       UInt32.ofNat (read_discriminant error.2).val.toNat⟩

def soroban_env_common.error.Error.from_type_and_code
    (kind : stellar_xdr.generated.sc_error_type.ScErrorType)
    (code : stellar_xdr.generated.sc_error_code.ScErrorCode) : Result soroban_env_common.error.Error :=
  soroban_env_common.error.Error.Insts.CoreConvertFromPairScErrorTypeScErrorCode.from (kind, code)

namespace NativeStorageHas.Code

def budget.Budget.Insts.CoreCloneClone.clone (value : budget.Budget) : Result budget.Budget := .ok value

def budget.Budget.Insts.Soroban_env_hostBudgetAsBudget.as_budget (value : budget.Budget) :
    Result budget.Budget := .ok value

def budget.Budget.Insts.Soroban_env_commonCompareCompareLedgerKeyHostError.compare
    (_ : budget.Budget) (_ _ : stellar_xdr.generated.ledger_key.LedgerKey) :
    Result (core.result.Result Ordering host.error.HostError) := .fail .undef

def host.error.HostError.Insts.CoreConvertFrom.from {T : Type _}
    (inst : core.convert.From soroban_env_common.error.Error T) (value : T) :
    Result host.error.HostError := inst.«from» value

/- These declarations belong to the metered map dictionaries. The lookup
   projection reads the supplied result and evaluates none of them. -/
def U32.Insts.Soroban_env_hostHostDeclared_sizeDeclaredSizeForMetering.DECLARED_SIZE :
    Result U64 := .fail .undef

def storage.AccessType.Insts.Soroban_env_hostHostDeclared_sizeDeclaredSizeForMetering.DECLARED_SIZE :
    Result U64 := .fail .undef

@[trait_default]
def host.metered_clone.MeteredClone.IS_SHALLOW.default {Self : Type _}
    (_ : host.metered_clone.MeteredClone Self) : Result Bool := .fail .undef

def host.metered_map.MeteredOrdMap.get {K : Type _} {V : Type} {Ctx Q : Type _}
    (_ : host.metered_clone.MeteredClone K) (_ : host.metered_clone.MeteredClone V)
    (_ : budget.AsBudget Ctx) (_ : soroban_env_common.compare.Compare Ctx K host.error.HostError)
    (_ : core.borrow.Borrow K Q) (_ : soroban_env_common.compare.Compare Ctx Q host.error.HostError)
    (result : host.metered_map.MeteredOrdMap K V Ctx) (_ : Q) (_ : Ctx) :
    Result (core.result.Result (Option V) host.error.HostError) := result

def host.Host.budget_ref (env : host.Host) : Result budget.Budget := .ok env.budget

def Shared0Host.Insts.Soroban_env_hostBudgetAsBudget.as_budget
    (env : host.Host) : Result budget.Budget := .ok env.budget

def alloc.rc.Rc.Insts.Soroban_env_hostHostMetered_cloneMeteredAlloc.metered_new
    {T B : Type _} (_ : host.declared_size.DeclaredSizeForMetering T)
    (meter : budget.AsBudget B) (value : T) (context : B) : HostCall (alloc.rc.Rc T) := do
  let b ← meter.as_budget context
  let charged ← b.keyAllocation
  match charged with
  | .Ok () => .ok (.Ok value)
  | .Err error => .ok (.Err error)

def stellar_xdr.generated.ledger_key.LedgerKey.Insts.Soroban_env_hostHostDeclared_sizeDeclaredSizeForMetering.DECLARED_SIZE :
    Result U64 := .fail .undef

def host.frame.Host.get_current_contract_id_internal (env : host.Host) :
    HostCall stellar_xdr.generated.contract_id.ContractId := env.currentContractId

def host.conversion.Host.from_host_val_for_storage (env : host.Host) (value : U64) :
    HostCall stellar_xdr.generated.sc_val.ScVal := env.toStorageScVal value

def storage.Host.decorate_storage_error (env : host.Host) (error : host.error.HostError)
    (_ : stellar_xdr.generated.ledger_key.LedgerKey) (key : Option U64) :
    Result host.error.HostError := env.decorate error key

end NativeStorageHas.Code

def alloc.rc.Rc.Insts.Soroban_env_hostHostDeclared_sizeDeclaredSizeForMetering.DECLARED_SIZE
    (_ : Type _) : Result U64 := .fail .undef

def Pair.Insts.Soroban_env_hostHostDeclared_sizeDeclaredSizeForMetering.DECLARED_SIZE
    {K V : Type _} (_ : host.declared_size.DeclaredSizeForMetering K)
    (_ : host.declared_size.DeclaredSizeForMetering V) : Result U64 := .fail .undef

def core.option.Option.Insts.Soroban_env_hostHostDeclared_sizeDeclaredSizeForMetering.DECLARED_SIZE
    {C : Type _} (_ : host.declared_size.DeclaredSizeForMetering C) : Result U64 := .fail .undef

def Pair.Insts.Soroban_env_hostHostMetered_cloneMeteredClone.IS_SHALLOW
    {K V : Type _} (_ : host.metered_clone.MeteredClone K) (_ : host.metered_clone.MeteredClone V) :
    Result Bool := .fail .undef

def core.option.Option.Insts.Soroban_env_hostHostMetered_cloneMeteredClone.IS_SHALLOW
    {C : Type _} (_ : host.metered_clone.MeteredClone C) : Result Bool := .fail .undef

def core.option.Option.as_ref {T : Type _} (value : Option T) : Result (Option T) := .ok value

def core.option.Option.ok_or_else {T E F : Type _} (produce : core.ops.function.FnOnce F Unit E)
    (value : Option T) (data : F) : Result (core.result.Result T E) :=
  match value with
  | some item => .ok (.Ok item)
  | none => do
    let error ← produce.call_once data ()
    .ok (.Err error)

namespace NativeStorageHas.Code

def host.frame.Frame.instance (frame : host.frame.Frame) :
    Result (Option stellar_xdr.generated.sc_contract_instance.ScContractInstance) := .ok frame

def storage.InstanceStorageMap.from_instance_xdr
    (instanceBytes : stellar_xdr.generated.sc_contract_instance.ScContractInstance)
    (env : host.Host) : HostCall storage.InstanceStorageMap := do
  let decoded ← env.decodeInstance instanceBytes
  match decoded with
  | .Ok values => .ok (.Ok ⟨values, false⟩)
  | .Err error => .ok (.Err error)

def host.error.Host.err (_ : host.Host) (kind : stellar_xdr.generated.sc_error_type.ScErrorType)
    (code : stellar_xdr.generated.sc_error_code.ScErrorCode) (_ : Str) (_ : Slice U64) :
    Result host.error.HostError :=
  .ok ⟨UInt32.ofNat (read_discriminant kind).val.toNat, UInt32.ofNat (read_discriminant code).val.toNat⟩

def contextOfInput (input : InstanceContextInput) : host.frame.Context :=
  ⟨input.instanceBytes, none, input.cached.map (fun (values, modified) => ⟨values, modified⟩),
   input.linearMemCharged⟩

/-- The projected borrow supplies the top context or its HostError. The callback still
    computes the exact updated context, even though the accessor's return is a Rust Result. -/
def host.frame.Host.with_current_context_mut {F U : Type _}
    (applies : core.ops.function.FnOnce F host.frame.Context
      (core.result.Result U host.error.HostError × host.frame.Context))
    (env : host.Host) (f : F) : HostCall U := do
  let acquired ← env.currentContext
  match acquired with
  | .Err error => .ok (.Err error)
  | .Ok input => do
    let applied ← applies.call_once f (contextOfInput input)
    .ok applied.1

def storageOfInput (input : DurableStorageInput) : storage.Storage where
  footprint := do
    let declared ← input.footprint
    match declared with
    | .Err error => .ok (.Err error)
    | .Ok slot =>
      .ok (.Ok (slot.map fun write => if write then .ReadWrite else .ReadOnly))
  mode := .Enforcing
  map := input.entries

def host.Host.try_borrow_storage_mut (env : host.Host) :
    Result (core.result.Result (core.cell.RefMut storage.Storage) host.error.HostError ×
      (core.result.Result (core.cell.RefMut storage.Storage) host.error.HostError → Unit)) := do
  let acquired ← env.durableStorage
  let guard := match acquired with
    | .Err error => .Err error
    | .Ok input => .Ok (storageOfInput input)
  .ok (guard, fun _ => ())

def host.native_instance_storage_lookup (values : storage.InstanceStorageMap) (_ : U64)
    (_ : host.Host) : HostCall (Option U64) :=
  values.map

end NativeStorageHas.Code
