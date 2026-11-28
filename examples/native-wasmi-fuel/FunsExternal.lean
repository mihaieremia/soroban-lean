module
public import Aeneas
public import NativeWasmiFuel.Code.Types
@[expose] public section

open Aeneas Aeneas.Std

@[rust_fun "core::option::{core::option::Option<@T>}::unwrap_or_else"]
def core.option.Option.unwrap_or_else
    {T F : Type _} (call : core.ops.function.FnOnce F Unit T)
    (value : Option T) (fallback : F) : Result T :=
  match value with
  | some value => .ok value
  | none => call.call_once fallback ()

/-- An immutable shared reference projects to the value it contains. -/
@[rust_fun "alloc::sync::{core::ops::deref::Deref<alloc::sync::Arc<@T>, @T>}::deref"]
def alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref
    {T : Type _} (_ : Type _) (value : alloc.sync.Arc T) : Result T :=
  .ok value

@[rust_fun "core::result::{core::result::Result<@T, @E>}::ok"]
def core.result.Result.ok {T E : Type _} : core.result.Result T E → Result (Option T)
  | .Ok value => .ok (some value)
  | .Err _ => .ok none

@[rust_fun "core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch"]
def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type _} :
    Option T → Result (core.ops.control_flow.ControlFlow (Option Never) T)
  | some value => .ok (.Continue value)
  | none => .ok (.Break none)

@[rust_fun "core::option::{core::ops::try_trait::FromResidual<core::option::Option<@T>, core::option::Option<!>>}::from_residual"]
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
    (T : Type _) : Option Never → Result (Option T)
  | some impossible => impossible.casesOn
  | none => .ok none
