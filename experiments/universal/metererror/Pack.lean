import MeterFrom

namespace SorobanUniversal.Sequence.MeterError
open Aeneas Aeneas.Std srbl_host30.stellar_xdr.generated.sc_error_type
open srbl_host30.stellar_xdr.generated.sc_error_code
open NativeMeter NativeMeter.soroban_env_common.val
open Joined Delivery SorobanLean.Host

def word : Cause → U64
  | .conflict => 30064771587#u64
  | .limit => 21474838275#u64
  | .internal => 30064772867#u64
  | .disabled => 25769804035#u64

def borrow (T : Type) :=
  NativeMeter.soroban_env_host.host.error.TryBorrowOrErrRefCellT.try_borrow_mut_or_err.closure.Insts.CoreOpsFunctionFnOnceTupleBorrowMutErrorError.call_once
    (T := T) () ()

def pair (D : Type) (t : MeterScErrorType) (e : MeterScErrorCode) :=
  NativeMeter.soroban_env_host.host.error.HostError.Insts.CoreConvertFrom.from (D := D)
    NativeMeter.soroban_env_common.error.Error.Insts.CoreConvertFromPairScErrorTypeScErrorCode (t, e)

def native (T D : Type) : Cause → Result (Err D)
  | .conflict => do
    let bits ← borrow T
    srbl_failure.make_error bits
  | .disabled => do
    let e ← DisabledExtract.soroban_env_host.vm.fuel_refillable.FuelRefillableCallerAHost.fuel_consumed.closure.Insts.CoreOpsFunctionFnOnceTupleHostError.call_once
      (D := D) () ()
    Result.ok ⟨e.error, e.info⟩
  | .limit => do
    let e ← pair D .Budget .ExceededLimit
    Result.ok ⟨e.error, e.info⟩
  | .internal => do
    let e ← pair D .Budget .InternalError
    Result.ok ⟨e.error, e.info⟩

theorem packed (T D : Type) (k : Cause) :
    native T D k = .ok ⟨word k, none⟩ := by
  cases k
  case disabled => simp only [native, DisabledMeter.host, bind_ok, word]
  all_goals
    simp only [native, word, borrow, pair, Aeneas.Std.uncurry,
      NativeMeter.soroban_env_host.host.error.TryBorrowOrErrRefCellT.try_borrow_mut_or_err.closure.Insts.CoreOpsFunctionFnOnceTupleBorrowMutErrorError.call_once,
      NativeMeter.soroban_env_host.host.error.HostError.Insts.CoreConvertFrom.from, core.convert.IntoFrom.into,
      NativeMeter.soroban_env_common.error.Error.Insts.CoreConvertFromPairScErrorTypeScErrorCode.from,
      NativeMeter.soroban_env_common.error.Error.from_type_and_code,
      NativeMeter.soroban_env_common.error.Error.from_major_minor, Val.from_major_minor_and_tag,
      Val.from_body_and_tag, TAG_BITS, MINOR_BITS, lift, bind_ok, HShiftLeft.hShiftLeft,
      UScalar.shiftLeft_UScalar, UScalar.shiftLeft, UScalar.ofNatCore_val_eq,
      UScalarTy.U64_numBits_eq, Nat.reduceLT, ite_true, Failure.from_error]
    rfl

theorem decode (k : Cause) :
    GuestAbi.immediate (word k).bv =
      .ok (.error ⟨UInt32.ofNat (key k).1, UInt32.ofNat (key k).2⟩) := by
  cases k <;> rfl

theorem recover (D : Type) (k : Cause) (frame : Option Nat) :
    let e : Err D := ⟨word k, none⟩
    TraceCells.wrapError e = TrapTransport.reason (TrapTransport.route frame ⟨(), e⟩) ∧
    TrapTransport.execute (want := ()) frame TrapTransport.validation
      (.input (⟨(), e⟩ : Sigma (Payload D))) = some (.done (.found e)) := by
  exact ⟨by cases frame <;> rfl, TrapTransport.exact_payload (P := Payload D) frame () _⟩

end SorobanUniversal.Sequence.MeterError
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.MeterError.packed
#emit_soroban_theorem_type SorobanUniversal.Sequence.MeterError.decode
#emit_soroban_theorem_type SorobanUniversal.Sequence.MeterError.recover
