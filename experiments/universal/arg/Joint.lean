import BorrowProof
import Validated
import LocalGetterProof
import LocalWord

namespace SequenceResult
open Aeneas Aeneas.Std SorobanLean.Host.Value srbl_Body
open srbl_Wire.soroban_env_common.num.U32Val.Insts.Soroban_env_hostVmDispatchRelativeObjectConversion
open srbl_Body.soroban_env_host.ledger_info
set_option linter.concreteInstances false

variable [G : GetterTypes] {Trap : Type}

/-- Argument of the marshaler is the actual validated getter result. -/
theorem marshal (trap : core.convert.From Trap G.error) (host : G.host) (x : U32) :
    marshal_relative_from_self trap ⟨fromU32 x.bv⟩ host =
      .ok (.Ok (.I64 ⟨fromU32 x.bv⟩)) := by
  simp only [marshal_relative_from_self, DispatchWord.absolute_identity, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    srbl_Wire.soroban_env_common.num.U32Val.Insts.Soroban_env_commonValWasmiMarshal.marshal_from_self,
    srbl_Wire.soroban_env_common.val.Val.Insts.Soroban_env_commonValWasmiMarshal.marshal_from_self,
    srbl_Wire.soroban_env_common.val.Val.get_payload, srbl_Wire.soroban_env_common.num.U32Val.to_val,
    lift]
  rfl

variable [C : CallerModel]

def chain (ops : Validation.Operations G.host G.error)
    (trap : core.convert.From Trap G.error) (read : G.host → Except G.error LedgerInfo)
    (host : G.host) (caller : Option C.value) :
    Result (Except G.error (core.result.Result srbl_Wire.soroban_wasmi.value.Value Trap)) := do
  let r ← @getter C G (HostGetter.access read) host caller
  match r.1 with
  | .Err e => Result.ok (.error e)
  | .Ok word =>
    let checked ← Validation.validate ops word host
    match checked with
    | .Err e => Result.ok (.error e)
    | .Ok v =>
      let wire ← marshal_relative_from_self trap v host
      Result.ok (.ok wire)

theorem correct (ops : Validation.Operations G.host G.error)
    (trap : core.convert.From Trap G.error) (read : G.host → Except G.error LedgerInfo)
    (host : G.host) (caller : Option C.value) :
    chain ops trap read host caller =
      .ok (match read host with
           | .error e => .error e
           | .ok li => .ok (.Ok (.I64 ⟨fromU32 li.sequence_number.bv⟩))) := by
  rw [chain, HostGetter.getter_correct, bind_ok]
  cases read host <;> simp only [HostGetter.outcome, Validation.validated, bind_ok, marshal]

/-- Lift the extracted result path through the checked borrow schedule.
Diagnostics are supplied as a state transition. The trace and fuel phases
are outside this segment. -/
theorem borrowed {S : Type} (ops : Validation.Operations G.host G.error)
    (trap : core.convert.From Trap G.error)
    (snapshot : G.host → LedgerBorrow.Frame LedgerInfo S)
    (report : LedgerBorrow.Callback LedgerInfo → LedgerBorrow.Frame LedgerInfo S → G.error × S)
    (host : G.host) (caller : Option C.value) :
    let frame := snapshot host
    let busy := report (.error "Context" "InternalError" "host.0.ledger.try_borrow failed") frame
    let missing := report (.err "Context" "InternalError" "missing ledger info")
      {frame with flag := frame.flag + 1}
    let read := fun h => (LedgerBorrow.execute (snapshot h) id report).1
    (chain ops trap read host caller, (LedgerBorrow.execute frame id report).2) =
      if LedgerBorrow.available frame.flag then
        match frame.ledger with
        | some li => (.ok (.ok (.Ok (.I64 ⟨fromU32 li.sequence_number.bv⟩))), frame)
        | none => (.ok (.error missing.1), {frame with rest := missing.2})
      else (.ok (.error busy.1), {frame with rest := busy.2}) := by
  dsimp only
  rw [correct, LedgerBorrow.refinement]
  by_cases h : LedgerBorrow.available (snapshot host).flag <;>
    cases (snapshot host).ledger <;> simp [LedgerBorrow.run, h]

end SequenceResult
#assert_module_standard_axioms
#emit_soroban_theorem_type SequenceResult.marshal
#emit_soroban_theorem_type SequenceResult.correct
#emit_soroban_theorem_type SequenceResult.borrowed
