import Getter
import SorobanLean.Host.Value
import SorobanLean.ProofAudit

namespace HostGetter
open Aeneas Aeneas.Std srbl_host30 SorobanLean.Host.Value
open soroban_env_common.val soroban_env_host.ledger_info
open soroban_env_host.host.VmCallerEnvHostHostHostError.get_ledger_sequence.closure.Insts
set_option linter.concreteInstances false
variable [G : GetterTypes]

theorem closure_correct (li : LedgerInfo) :
    CoreOpsFunctionFnOnceTupleShared0LedgerInfoResultU32ValHostError.call_once () li =
      .ok (.Ok ⟨fromU32 li.sequence_number.bv⟩) := by
  simp only [CoreOpsFunctionFnOnceTupleShared0LedgerInfoResultU32ValHostError.call_once,
    core.convert.IntoFrom.into,
    soroban_env_common.num.U32Val.Insts.CoreConvertFromU32.from,
    Val.Insts.CoreConvertFromU32.from,
    Val.Insts.CoreConvertFromU32Val.from, soroban_env_common.num.Val.from_u32,
    Val.from_major_minor_and_tag, Val.from_body_and_tag,
    UScalar.ofNatCore_val_eq, UScalarTy.U64_numBits_eq, UScalarTy.U32_numBits_eq,
    bind_ok, Nat.reduceLT, ite_true, Result.ok.injEq, UScalar.cast_bv_eq, UScalar.bv_or,
    lift, HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft, MINOR_BITS,
    TAG_BITS, UScalar.eq_equiv_bv_eq, core.result.Result.Ok.injEq]
  change (((li.sequence_number.bv.setWidth 64 <<< 24) ||| 0#64) <<< 8) ||| 4#64 = _
  rw [fromU32, packFields_shift_or]
  simp [SorobanLean.Host.Value.Tag.u32Val]

/-- Lift an arbitrary read result. This explicitly leaves production state access open. -/
abbrev access (read : G.host → Except G.error LedgerInfo) : @LedgerAccess G where
  run inst host f :=
    match read host with
    | .error e => .ok (.Err e)
    | .ok li => inst.call_once f li

def outcome (read : Except G.error LedgerInfo) : core.result.Result U64 G.error :=
  match read with
  | .error e => .Err e
  | .ok li => .Ok ⟨fromU32 li.sequence_number.bv⟩

variable [C : CallerModel]

/-- Every accessor, including one that diverges or fails. -/
theorem getter_unfold [A : @LedgerAccess G] (host : G.host) (caller : Option C.value) :
    getter host caller =
      (do
        let r ← A.run CoreOpsFunctionFnOnceTupleShared0LedgerInfoResultU32ValHostError host ()
        Result.ok (r, caller, fun next => next)) := by rfl

theorem getter_correct (read : G.host → Except G.error LedgerInfo)
    (host : G.host) (caller : Option C.value) :
    @getter C G (access read) host caller =
      .ok (outcome (read host), caller, fun next => next) := by
  rw [@getter_unfold G C (access read)]
  change (do
    let r ← (match read host with
      | .error e => Result.ok (core.result.Result.Err e)
      | .ok li => CoreOpsFunctionFnOnceTupleShared0LedgerInfoResultU32ValHostError.call_once () li)
    Result.ok (r, caller, fun next : Option C.value => next)) = _
  cases read host with
  | error e => simp only [outcome, Bind.bind, bind_ok]
  | ok li => simp only [outcome, closure_correct, Bind.bind, bind_ok]

end HostGetter
#assert_module_standard_axioms
#emit_soroban_theorem_type HostGetter.closure_correct
#emit_soroban_theorem_type HostGetter.getter_unfold
#emit_soroban_theorem_type HostGetter.getter_correct
