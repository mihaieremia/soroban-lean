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
