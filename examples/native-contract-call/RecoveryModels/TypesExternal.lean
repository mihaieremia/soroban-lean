import Aeneas

open Aeneas Aeneas.Std

namespace NativeContractCall.Code

abbrev soroban_env_common.symbol.Symbol := Std.U64
abbrev soroban_env_common.val.VecObject := Std.U64
abbrev soroban_env_common.val.AddressObject := Std.U64
abbrev soroban_wasmi.func.caller.Caller (_ : Type _) := Nat
abbrev host.error.DebugInfo := Nat

structure ProjectedError where
  word : Std.U64
  diagnostics : Option host.error.DebugInfo

abbrev ContractIdWord := Array Std.U8 32#usize

/-- Results of the native helper calls at the point where this translation
observes them. The invocation receives the reentry mode and both call flags. -/
structure host.Host where
  unpack : Std.U64 → Except ProjectedError (alloc.vec.Vec Std.U64)
  resolve : Std.U64 → Except ProjectedError ContractIdWord
  invoke : ContractIdWord → Std.U64 → Slice Std.U64 → Nat → Bool → Bool →
    Except ProjectedError Std.U64

end NativeContractCall.Code
