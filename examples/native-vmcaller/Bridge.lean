import NativeVmCaller.Code.Funs

namespace NativeVmCaller.Bridge

open Aeneas Aeneas.Std
open Code Code.soroban_wasmi.func.caller Code.vmcaller_env
open Code.stellar_xdr.generated.sc_error_type Code.stellar_xdr.generated.sc_error_code

def contextInternal : Code.error.Error := 0x0000000700000203#u64

theorem context_type_code :
    read_discriminant ScErrorType.Context = 2#i32 ∧
    read_discriminant ScErrorCode.InternalError = 7#i32 := by
  exact ⟨rfl, rfl⟩

private theorem shift_tag (word : U64) :
    word <<< 8#usize = .ok (⟨word.bv <<< 8⟩ : U64) := rfl

private theorem shift_type (word : U64) :
    word <<< 24#usize = .ok (⟨word.bv <<< 24⟩ : U64) := rfl

theorem encode_context_internal :
    Code.error.Error.from_type_and_code .Context .InternalError = .ok contextInternal := by
  simp only [Code.error.Error.from_type_and_code, Code.error.Error.from_major_minor,
    Code.val.Val.from_major_minor_and_tag, Code.val.Val.from_body_and_tag, Code.val.MINOR_BITS,
    Code.val.TAG_BITS, shift_tag, shift_type, bind_ok, lift]
  rfl

/-- The short mutable borrow returns the replacement in the original Some
slot. The longer caller-region continuation keeps the old slot and recovers
the replacement's observed context from the updated view. -/
theorem replace_some {T : Type} (caller replacement : Caller T)
    (status : core.result.Result Unit Code.error.Error) :
    Code.native_vmcaller_proof.replace (some caller) replacement status =
      .ok (status, some replacement, fun view => (some caller, view.getD caller)) := by
  simp [Code.native_vmcaller_proof.replace, Option.getD]
  funext view
  cases view <;> rfl

theorem replace_none {T : Type} (replacement : Caller T)
    (status : core.result.Result Unit Code.error.Error) :
    Code.native_vmcaller_proof.replace none replacement status =
      .ok (.Err contextInternal, none, fun _ => (none, replacement)) := by
  simp only [Code.native_vmcaller_proof.replace, encode_context_internal, bind_ok]

/-- The extracted Some branch rejoins the Option before and after the
external operation's caller-region writeback. The result carries the exact
refill status, including Rust error returns. -/
theorem refill_some {T : Type} (caller : Caller T) (amount : U64)
    (status : Code.FuelStatus) (next : T) (restore : T → T)
    (effect : caller.refill caller.state amount = .ok (status, next, restore)) :
    let updated : Caller T := { caller with state := next }
    Code.native_vmcaller_proof.refill (some caller) amount =
      .ok (.Ok status.native, some updated, fun view =>
        let observed := view.getD updated
        some { observed with state := restore observed.state }) := by
  simp [Code.native_vmcaller_proof.refill, Caller.add_fuel, effect, Option.getD]
  funext view
  cases view <;> rfl

theorem refill_none {T : Type} (amount : U64) :
    Code.native_vmcaller_proof.refill (T := T) none amount =
      .ok (.Err contextInternal, none, fun _ => none) := by
  simp only [Code.native_vmcaller_proof.refill, encode_context_internal, bind_ok]

abbrev RefillResult := core.result.Result
  (core.result.Result Unit Code.soroban_wasmi.store.FuelError) Code.error.Error

/-- Close the extracted caller region using the view returned by the short
borrow. This is the composition boundary for a separately proved refill. -/
def finishRefill {T : Type}
    (execution : Result (RefillResult × VmCaller T × (VmCaller T → VmCaller T))) :
    Result (RefillResult × VmCaller T) := do
  let (result, view, restore) ← execution
  .ok (result, restore view)

theorem refill_writeback {T : Type} (caller : Caller T) (amount : U64)
    (status : Code.FuelStatus) (next : T) (restore : T → T)
    (effect : caller.refill caller.state amount = .ok (status, next, restore)) :
    finishRefill (Code.native_vmcaller_proof.refill (some caller) amount) =
      .ok (.Ok status.native, some { caller with state := restore next }) := by
  rw [refill_some caller amount status next restore effect]
  simp [finishRefill]

theorem absent_refill_writeback {T : Type} (amount : U64) :
    finishRefill (Code.native_vmcaller_proof.refill (T := T) none amount) =
      .ok (.Err contextInternal, none) := by
  rw [refill_none]
  simp [finishRefill]

end NativeVmCaller.Bridge
