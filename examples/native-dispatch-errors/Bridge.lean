import Augment.Funs
import SorobanLean.Host.GuestError
import SorobanLean.ProofAudit

namespace NativeDispatchErrors

open Aeneas Aeneas.Std soroban_env_host
open SorobanLean.Host
open SorobanLean.Wasm (Trap)

/-- The Aeneas translation returns the entire U32 success or host error. -/
theorem augment_preserves_result (receiver : host.Host)
    (result : core.result.Result soroban_env_common.num.U32Val host.error.HostError) :
    vm.dispatch.augment_for_dispatch receiver result = .ok result := by
  cases result with
  | Ok value => rfl
  | Err error =>
    rcases error with ⟨payload, info⟩
    cases info <;> simp [vm.dispatch.augment_for_dispatch,
      host.Host.Insts.Soroban_env_commonEnvEnvBaseHostError.augment_err_result,
      core.option.Option.is_none, host.error.Host.maybe_get_debug_info]

inductive DiagnosticLevel where
  | disabled
  | debug

/-- `none` represents contention when borrowing the diagnostic level. The
callback denotes only the value it writes through the captured `&mut HostError`. -/
def hostError (level : Option DiagnosticLevel) (callback : host.error.HostError → host.error.HostError)
    (payload : soroban_env_common.error.Error) : host.error.HostError :=
  let initial : host.error.HostError := ⟨payload, none⟩
  match level with
  | some .debug => callback initial
  | _ => initial

/-- Observable payload of the audited Wasmi `TrapReason::Host` constructor. -/
structure BoxedHostTrap where
  payload : host.error.HostError

def escalate (level : Option DiagnosticLevel) (callback : host.error.HostError → host.error.HostError)
    (input : host.error.HostError) : BoxedHostTrap :=
  ⟨hostError level callback input.error⟩

def trapOfWord (word : Value.Word) : Trap :=
  .hostError (UInt32.ofNat (Value.minor word).toNat) (UInt32.ofBitVec (Value.major word))

def observe (trap : BoxedHostTrap) : Trap := trapOfWord trap.payload.error.bv

/-- With diagnostics disabled, escalation returns the original packed Error. -/
theorem escalate_preserves_error (callback : host.error.HostError → host.error.HostError)
    (input : host.error.HostError) :
    (escalate (some .disabled) callback input).payload.error = input.error ∧
      observe (escalate (some .disabled) callback input) = trapOfWord input.error.bv := by
  exact ⟨rfl, rfl⟩

theorem escalate_preserves_error_on_borrow_failure
    (callback : host.error.HostError → host.error.HostError) (input : host.error.HostError) :
    (escalate none callback input).payload.error = input.error := rfl

def augmentThenEscalate (receiver : host.Host)
    (callback : host.error.HostError → host.error.HostError)
    (result : core.result.Result soroban_env_common.num.U32Val host.error.HostError) :
    Result (Except Trap soroban_env_common.num.U32Val) := do
  let next ← vm.dispatch.augment_for_dispatch receiver result
  match next with
  | .Ok value => .ok (.ok value)
  | .Err error => .ok (.error (observe (escalate (some .disabled) callback error)))

/-- The x/2 error path returns the caller's original Soroban type and code. -/
theorem augment_then_escalate_preserves_type_code (receiver : host.Host)
    (callback : host.error.HostError → host.error.HostError) (original : host.error.HostError)
    (error : ScError) (fromPayload : original.error.bv = GuestError.word error)
    (valid : GuestError.IsValid error) :
    augmentThenEscalate receiver callback (.Err original) =
      .ok (.error (.hostError error.kind error.code)) := by
  have fits : error.kind.toNat < 16777216 := by
    have bound := valid.1
    omega
  simp [augmentThenEscalate, augment_preserves_result, observe, escalate, hostError,
    fromPayload, trapOfWord, GuestError.word]
  rw [Nat.mod_eq_of_lt fits, UInt32.ofNat_toNat]

end NativeDispatchErrors

#audit_soroban_theorem NativeDispatchErrors.augment_preserves_result
#audit_soroban_theorem NativeDispatchErrors.escalate_preserves_error
#audit_soroban_theorem NativeDispatchErrors.escalate_preserves_error_on_borrow_failure
#audit_soroban_theorem NativeDispatchErrors.augment_then_escalate_preserves_type_code
