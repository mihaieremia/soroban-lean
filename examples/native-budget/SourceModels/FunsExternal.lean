module
public import Aeneas
public import NativeBudget.Code.Types
@[expose] public section

open Aeneas Aeneas.Std

/-- Rust core implements saturating multiplication with checked multiplication
and the maximum value on overflow. -/
@[rust_fun "core::num::{u64}::saturating_mul"]
def core.num.U64.saturating_mul (x y : U64) : Result U64 :=
  .ok ((U64.checked_mul x y).getD 18446744073709551615#u64)

/-- Rust evaluates the error closure only when the input is absent. -/
@[rust_fun "core::option::{core::option::Option<@T>}::ok_or_else"]
def core.option.Option.ok_or_else
    {T E F : Type _} (call : core.ops.function.FnOnce F Unit E)
    (result : Option T) (onError : F) : Result (core.result.Result T E) :=
  match result with
  | some value => .ok (.Ok value)
  | none => do
    let error ← call.call_once onError ()
    .ok (.Err error)

/-- The mutable instantiation forwards the current payload and writes the
updated payload back into the original `some` slot. -/
def core.option.Option.ok_or_else_mut
    {T E F : Type _} (call : core.ops.function.FnOnce F Unit E)
    (value : Option T) (onError : F) :
    Result (core.result.Result T E × (core.result.Result T E → Option T)) := do
  let result ← core.option.Option.ok_or_else call value onError
  .ok (result, fun updated => match value, updated with
    | some _, .Ok payload => some payload
    | _, _ => value)

/-- The mutable success payload of `Result::branch` can be updated by the
caller. The constructor and original error stay fixed on writeback. -/
def core.result.Result.Insts.CoreOpsTry.branch_mut
    {T E : Type _} (value : core.result.Result T E) :
    Result (core.ops.control_flow.ControlFlow (core.result.Result Never E) T ×
      (core.ops.control_flow.ControlFlow (core.result.Result Never E) T → core.result.Result T E)) := do
  let flow ← core.result.Result.Insts.CoreOpsTry.branch value
  .ok (flow, fun updated => match value, updated with
    | .Ok _, .Continue payload => .Ok payload
    | _, _ => value)

/-- The extracted helper observes the forward result of moving an owned guard
through `map_err`. Its discarded continuation has no modeled effect. -/
def core.result.Result.map_err_refmut
    {T E F O : Type _} (fnOnce : core.ops.function.FnOnce O E F)
    (value : core.result.Result T E) (closure : O) :
    Result (core.result.Result T F × (core.result.Result T F → Unit)) := do
  let result ← core.result.Result.map_err fnOnce value closure
  .ok (result, fun _ => ())

@[rust_fun "core::cell::{core::cell::RefCell<@T>}::try_borrow_mut"]
def core.cell.RefCell.try_borrow_mut {T : Type _} (cell : core.cell.RefCell T) :
    let Borrow := core.result.Result (core.cell.RefMut T) NativeBudget.Code.core.cell.BorrowMutError
    Result (Borrow × (Borrow → Unit)) :=
  .ok ((match cell.acquireMut with
    | some (_, guard) => .Ok guard
    | none => .Err ()), fun _ => ())

@[rust_fun "core::cell::{core::ops::deref::DerefMut<core::cell::RefMut<'0, @T>, @T>}::deref_mut"]
def core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut {T : Type _} (guard : core.cell.RefMut T) :
    Result (T × (T → core.cell.RefMut T) × (core.cell.RefMut T → core.cell.RefMut T)) :=
  .ok (guard.contents, fun contents => ⟨contents⟩, id)

@[rust_fun "core::cell::{core::ops::deref::Deref<core::cell::RefMut<'0, @T>, @T>}::deref"]
def core.cell.RefMut.Insts.CoreOpsDerefDeref.deref {T : Type _} (guard : core.cell.RefMut T) :
    Result T :=
  .ok guard.contents

@[rust_fun "alloc::rc::{core::ops::deref::Deref<alloc::rc::Rc<@T>, @T>}::deref"]
def alloc.rc.Rc.Insts.CoreOpsDerefDeref.deref {T : Type _} (_ : Type _) (receiver : alloc.rc.Rc T) :
    Result T :=
  .ok receiver

open NativeBudget.Code.stellar_xdr.generated

/-- Project a host error value to its type and code discriminants. -/
@[rust_fun "soroban_env_common::error::{soroban_env_common::error::Error}::from_type_and_code"]
def soroban_env_common.error.Error.from_type_and_code
    (kind : sc_error_type.ScErrorType) (code : sc_error_code.ScErrorCode) :
    Result soroban_env_common.error.Error :=
  .ok (read_discriminant kind, read_discriminant code)

/-- The tuple conversion forwards to the same error constructor as the lookup
failure. -/
@[rust_fun
  "soroban_env_common::error::{core::convert::From<soroban_env_common::error::Error, (stellar_xdr::generated::sc_error_type::ScErrorType, stellar_xdr::generated::sc_error_code::ScErrorCode)>}::from"]
def soroban_env_common.error.Error.Insts.CoreConvertFromPairScErrorTypeScErrorCode.from
    (error : sc_error_type.ScErrorType × sc_error_code.ScErrorCode) :
    Result soroban_env_common.error.Error :=
  soroban_env_common.error.Error.from_type_and_code error.1 error.2
