import NativeWasmiExport.Code.Types
import SorobanLean.Host.ValueIntegrity

open Aeneas.Std

namespace NativeWasmiExport.Code

/-- The separate native value-ABI checker verifies this word predicate. -/
def soroban_env_common.val.Val.is_good (value : soroban_env_common.val.Val) : Result _root_.Bool :=
  .ok (SorobanLean.Host.ValueIntegrity.isGood value.bv)

@[rust_fun "core::option::{core::option::Option<@T>}::ok_or_else"]
def core.option.Option.ok_or_else {T E F : Type} (callback : core.ops.function.FnOnce F Unit E)
    (value : Option T) (error : F) : Result (core.result.Result T E) :=
  match value with
  | some valid => .ok (.Ok valid)
  | none => do
    let failed ← callback.call_once error ()
    .ok (.Err failed)

end NativeWasmiExport.Code
