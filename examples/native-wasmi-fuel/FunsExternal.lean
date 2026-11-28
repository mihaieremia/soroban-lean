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
