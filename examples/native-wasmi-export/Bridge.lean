import NativeWasmiExport.Code.Funs
import SorobanLean.ProofAudit
import SorobanLean.Wasm.VM

namespace NativeWasmiExport

open Aeneas.Std
open NativeWasmiExport.Code
open SorobanLean.Host

abbrev Word := BitVec 64
abbrev TrapCode := Code.wasmi_core.trap.TrapCode

/-- Native stack backing is in address order. The cursor records the live prefix. -/
structure Stack where
  backing : List Word
  cursor : Nat

/-- The admitted root frame has no locals or suspended caller. The pinned
executor's `DropKeep` has zero drop and one keep, and draining resets the cursor. -/
def drainRoot (stack : Stack) : List Word × Stack :=
  (stack.backing.take stack.cursor, { stack with cursor := 0 })

def wasmResult (word : Word) : Aeneas.Std.I64 := ⟨word⟩

def pack (error : ScError) : Aeneas.Std.U64 := ⟨GuestError.word error⟩

theorem drain_root_one (word : Word) (spare : List Word) :
    drainRoot ⟨word :: spare, 1⟩ = ([word], ⟨word :: spare, 0⟩) := rfl

/-- Wasmi's translated untyped-to-I64 conversion preserves all 64 bits. -/
theorem dynamic_write_preserves_word (word : Word) :
    Code.vm.proof_export_write_i64 ⟨word⟩ = .ok (wasmResult word) := by
  have castWord : UScalar.hcast .I64 (⟨word⟩ : Aeneas.Std.U64) = wasmResult word := by
    change (⟨word.setWidth 64⟩ : Aeneas.Std.I64) = ⟨word⟩
    rw [BitVec.setWidth_eq]
  simp only [Code.vm.proof_export_write_i64,
    Code.wasmi_core.untyped.UntypedValue.Insts.CoreConvertFromU64.from,
    Code.I64.Insts.CoreConvertFromUntypedValue.from,
    Code.wasmi_core.untyped.UntypedValue.to_bits, core.convert.IntoFrom.into, bind_ok, castWord]

theorem marshal_preserves_word (word : Word) :
    Code.vm.proof_export_marshal_i64 (wasmResult word) =
      .ok (if ValueIntegrity.isGood word then some (⟨word⟩ : Aeneas.Std.U64) else none) := by
  have castWord : IScalar.hcast .U64 (wasmResult word) = (⟨word⟩ : Aeneas.Std.U64) := by
    change (⟨word.signExtend 64⟩ : Aeneas.Std.U64) = ⟨word⟩
    rw [BitVec.signExtend_eq]
  simp only [Code.vm.proof_export_marshal_i64,
    Code.soroban_env_common.val.Val.Insts.Soroban_env_commonValWasmiMarshal.try_marshal_from_value,
    Code.soroban_env_common.val.Val.from_payload, Code.soroban_env_common.val.Val.is_good,
    Code.soroban_env_common.val.Val.get_payload, bind_ok, lift, castWord]
  split <;> simp_all

def trapError : TrapCode → ScError
  | .UnreachableCodeReached => ⟨1, 6⟩
  | .MemoryOutOfBounds | .TableOutOfBounds => ⟨1, 1⟩
  | .IndirectCallToNull => ⟨1, 3⟩
  | .IntegerDivisionByZero | .IntegerOverflow | .BadConversionToInteger => ⟨1, 0⟩
  | .BadSignature => ⟨1, 8⟩
  | .StackOverflow | .OutOfFuel | .GrowthOperationLimited => ⟨7, 5⟩

theorem builtin_trap_payload (code : TrapCode) :
    Code.vm.proof_export_trap_code code = .ok (pack (trapError code)) := by
  cases code <;> cbv

private theorem conversion_error_payload :
    Code.vm.proof_export_conversion_error = .ok (pack ⟨8, 8⟩) := by cbv

theorem settlement_failure_overrides (word : Aeneas.Std.U64)
    (call : core.result.Result Aeneas.Std.I64 Code.vm.ExportFailure) :
    Code.vm.proof_export_finish (.Err word) call = .ok (.Err word) := by
  simp [Code.vm.proof_export_finish, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok,
    core.convert.FromSame.from]

theorem accepts_written_i64 (word : Word) :
    Code.vm.proof_export_finish (.Ok ()) (.Ok (wasmResult word)) =
      .ok (if ValueIntegrity.isGood word then .Ok ⟨word⟩ else .Err (pack ⟨8, 8⟩)) := by
  simp only [Code.vm.proof_export_finish, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    marshal_preserves_word]
  split <;>
    simp [core.option.Option.ok_or_else, Code.P.Insts.CoreOpsFunctionFnOnceTupleU64.call_once,
      conversion_error_payload, bind_ok]

/-- Compose the native writer with the successful-settlement boundary. -/
theorem writes_then_checks_i64 (word : Word) :
    Aeneas.Std.bind (Code.vm.proof_export_write_i64 ⟨word⟩)
        (fun written => Code.vm.proof_export_finish (.Ok ()) (.Ok written)) =
      .ok (if ValueIntegrity.isGood word then .Ok ⟨word⟩ else .Err (pack ⟨8, 8⟩)) := by
  rw [dynamic_write_preserves_word, bind_ok, accepts_written_i64]

theorem forwards_builtin_trap (code : TrapCode) :
    Code.vm.proof_export_finish (.Ok ()) (.Err (.Wasm code)) =
      .ok (.Err (pack (trapError code))) := by
  simp [Code.vm.proof_export_finish, core.result.Result.Insts.CoreOpsTry.branch,
    builtin_trap_payload, bind_ok]

theorem forwards_host_trap (word : Aeneas.Std.U64) :
    Code.vm.proof_export_finish (.Ok ()) (.Err (.Host word)) = .ok (.Err word) := by
  simp [Code.vm.proof_export_finish, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]

theorem forwards_other_error (converted : Aeneas.Std.U64) :
    Code.vm.proof_export_finish (.Ok ()) (.Err (.Other converted)) = .ok (.Err converted) := by
  simp [Code.vm.proof_export_finish, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]

theorem foreign_trap_becomes_internal_error :
    Code.vm.proof_export_finish (.Ok ()) (.Err .Foreign) = .ok (.Err (pack ⟨1, 7⟩)) := by cbv

open SorobanLean.Wasm in
/-- The model's empty outer frame returns the same one kept i64 as the native
root drain. Host fuel settlement and relative-word conversion are separate. -/
theorem root_return_matches_vm (m : Module) (host : VM.Host σ) (limits : VM.LimitsConfig)
    (state : VM.State σ) (word : Word) (spare : List Word)
    (labels : state.frame.labels = []) (callers : state.callers = [])
    (result : state.frame.result = some .i64) (stack : state.frame.stack = [.i64 word]) :
    let before := { state with frame := { state.frame with code := [] } }
    drainRoot ⟨word :: spare, 1⟩ = ([word], ⟨word :: spare, 0⟩) ∧
      VM.step m host limits before = .done (.ok (some (.i64 word))) before := by
  refine ⟨drain_root_one word spare, ?_⟩
  rw [VM.end_function_step m host limits state labels]
  simp [result, stack, callers, Value.type]

open SorobanLean.Wasm in
/-- An explicit return under the same root shape keeps the same i64. -/
theorem root_explicit_return_matches_vm (m : Module) (host : VM.Host σ) (limits : VM.LimitsConfig)
    (state : VM.State σ) (word : Word) (spare : List Word)
    (callers : state.callers = []) (result : state.frame.result = some .i64)
    (stack : state.frame.stack = [.i64 word]) :
    let before := { state with frame := { state.frame with code := [.ret] } }
    let after := { state with frame := { state.frame with code := [] } }
    drainRoot ⟨word :: spare, 1⟩ = ([word], ⟨word :: spare, 0⟩) ∧
      VM.step m host limits before = .done (.ok (some (.i64 word))) after := by
  refine ⟨drain_root_one word spare, ?_⟩
  rw [VM.return_step m host limits state [], VM.branch_to_function m host limits state []]
  simp [result, stack, callers, Value.type]

end NativeWasmiExport

#audit_soroban_theorem NativeWasmiExport.drain_root_one
#audit_soroban_theorem NativeWasmiExport.dynamic_write_preserves_word
#audit_soroban_theorem NativeWasmiExport.marshal_preserves_word
#audit_soroban_theorem NativeWasmiExport.builtin_trap_payload
#audit_soroban_theorem NativeWasmiExport.settlement_failure_overrides
#audit_soroban_theorem NativeWasmiExport.accepts_written_i64
#audit_soroban_theorem NativeWasmiExport.writes_then_checks_i64
#audit_soroban_theorem NativeWasmiExport.forwards_builtin_trap
#audit_soroban_theorem NativeWasmiExport.forwards_host_trap
#audit_soroban_theorem NativeWasmiExport.forwards_other_error
#audit_soroban_theorem NativeWasmiExport.foreign_trap_becomes_internal_error
#audit_soroban_theorem NativeWasmiExport.root_return_matches_vm
#audit_soroban_theorem NativeWasmiExport.root_explicit_return_matches_vm
