module
public import Aeneas
@[expose] public section

open Aeneas.Std

namespace NativeDispatchControl.Code

inductive Getter where
  | version | sequence | maxLiveUntil

inductive wasmi_core.trap.Trap where
  | hostError (kind code : UInt32)
  | badSignature

abbrev soroban_env_common.num.U32Val := U64
abbrev host.error.HostError := U64

/-- Observe the mutable caller and the outcome of each host operation.
The budget charge and diagnostics expose their results to the dispatcher.
Their shared host writeback is a separate boundary. -/
structure host.Host where
  settle : Nat → Except wasmi_core.trap.Trap Unit × Nat
  charge : Except wasmi_core.trap.Trap Unit
  invoke : Getter → Nat → Except U64 U64 × Nat
  augment : Except U64 U64 → Except U64 U64
  validate : U64 → Except wasmi_core.trap.Trap U64
  marshal : U64 → Except wasmi_core.trap.Trap (I32 ⊕ I64)
  escalate : U64 → wasmi_core.trap.Trap
  refill : Nat → Except wasmi_core.trap.Trap Unit × Nat

abbrev soroban_wasmi.func.caller.Caller (T : Type) := T × Nat
abbrev soroban_wasmi.externref.ExternRef := Unit
abbrev soroban_wasmi.func.funcref.FuncRef := Unit
abbrev wasmi_core.nan_preserving_float.F64 := Unit
abbrev wasmi_core.nan_preserving_float.F32 := Unit

end NativeDispatchControl.Code
