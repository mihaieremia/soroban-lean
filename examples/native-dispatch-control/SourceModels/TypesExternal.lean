import Aeneas
import SorobanLean.Host.ImportDispatch

open Aeneas.Std

namespace NativeDispatchControl.Code

inductive Getter where
  | version | sequence | maxLiveUntil

abbrev wasmi_core.trap.Trap := SorobanLean.Wasm.Trap

abbrev soroban_env_common.num.U32Val := U64
abbrev host.error.HostError := U64

/-- The caller projection includes the budget shared with the cloned host,
    the Wasmi fuel counters and the optional ledger context. -/
abbrev DispatchState :=
  SorobanLean.Host.ImportDispatch.MeteredState (Option SorobanLean.Host.LedgerContext.Info)

/-- Runtime operations are supplied at the extracted dispatcher boundary.
    The mutable caller methods return their projected state on either result. -/
structure host.Host where
  settle : DispatchState → Except wasmi_core.trap.Trap Unit × DispatchState
  charge : DispatchState → Except wasmi_core.trap.Trap Unit × DispatchState
  invoke : Getter → DispatchState → Except U64 U64 × DispatchState
  augment : Except U64 U64 → Except U64 U64
  validate : U64 → Except wasmi_core.trap.Trap U64
  marshal : U64 → Except wasmi_core.trap.Trap (I32 ⊕ I64)
  escalate : U64 → wasmi_core.trap.Trap
  refill : DispatchState → Except wasmi_core.trap.Trap Unit × DispatchState

abbrev soroban_wasmi.func.caller.Caller (T : Type) := T × DispatchState
abbrev soroban_wasmi.externref.ExternRef := Unit
abbrev soroban_wasmi.func.funcref.FuncRef := Unit
abbrev wasmi_core.nan_preserving_float.F64 := Unit
abbrev wasmi_core.nan_preserving_float.F32 := Unit

end NativeDispatchControl.Code
