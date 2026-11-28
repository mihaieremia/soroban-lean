module
public import Aeneas
@[expose] public section

open Aeneas Aeneas.Std

@[rust_fun "core::option::{core::option::Option<@T>}::unwrap_or_else"]
def core.option.Option.unwrap_or_else
    {T F : Type _} (call : core.ops.function.FnOnce F Unit T)
    (value : Option T) (fallback : F) : Result T :=
  match value with
  | some value => .ok value
  | none => call.call_once fallback ()
