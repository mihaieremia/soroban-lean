import ExtractedLifecycle

namespace Lifecycle

variable {H D E S : Type}

theorem call_exact (ops : Hooks H D E S) (name : String) (args : List D)
    (flag : BitVec 64) (hook : Option H) (s : S) :
    traceCall ops name args flag hook s = run ops (.envCall name args) flag hook s := by
  cases hook <;> simp only [BitVec.add_sub_cancel, traceCall, run, release, LedgerBorrow.wrapping_test]

theorem return_exact (ops : Hooks H D E S) (name : String) (result : Except E D)
    (flag : BitVec 64) (hook : Option H) (s : S) :
    traceReturn ops name result flag hook s = run ops (.envRet name result) flag hook s := by
  cases hook <;> simp only [BitVec.add_sub_cancel, traceReturn, run, release, LedgerBorrow.wrapping_test]

theorem release_safe (r : Reply E S) :
    (r.flag - 1).toInt = r.flag.toInt - 1 ∧
    0 ≤ r.flag.toInt - 1 ∧ r.flag.toInt - 1 < 2 ^ 63 := by
  have pos := r.positive
  have bound := r.flag.isLt
  simp only [BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide, BitVec.toNat_sub,
    show (1 : BitVec 64).toNat = 1 by rfl, decide_eq_true_eq] at pos ⊢
  split at pos <;> split <;> omega

theorem balanced (ops : Hooks H D E S) (ev : Event D E) (flag : BitVec 64) (h : H) (s : S)
    (ok : LedgerBorrow.available flag)
    (same : (ops.invoke h ev (flag + 1) s).flag = flag + 1) :
    run ops ev flag (some h) s =
      let r := ops.invoke h ev (flag + 1) s
      (r.result, flag, r.rest) := by
  simp only [run, ok, ite_true, release, same, BitVec.add_sub_cancel]

theorem sequence (ops : Hooks H D E S) (flag : BitVec 64) (h : H) (s : S)
    (result : Except E D) (ok : LedgerBorrow.available flag) :
    traceCall ops "get_ledger_sequence" [] flag (some h) s =
      release (ops.invoke h (.envCall "get_ledger_sequence" []) (flag + 1) s) ∧
    traceReturn ops "get_ledger_sequence" result flag (some h) s =
      release (ops.invoke h (.envRet "get_ledger_sequence" result) (flag + 1) s) := by
  simp [call_exact, return_exact, run, ok]

end Lifecycle
#assert_module_standard_axioms
#emit_soroban_theorem_type Lifecycle.call_exact
#emit_soroban_theorem_type Lifecycle.return_exact
#emit_soroban_theorem_type Lifecycle.release_safe
#emit_soroban_theorem_type Lifecycle.balanced
#emit_soroban_theorem_type Lifecycle.sequence
