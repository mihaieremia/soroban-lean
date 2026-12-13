import BorrowFlow

namespace LedgerBorrow

variable {L S E A : Type}

/-- Checked isize subtraction by one cannot overflow on the drop path. -/
theorem release_safe (flag : BitVec 64) (h : available flag) :
    0 < (flag + 1).toInt ∧ (flag + 1).toInt - 1 = flag.toInt ∧
    0 ≤ (flag + 1).toInt - 1 ∧ (flag + 1).toInt - 1 < 2 ^ 63 := by
  have pos := (wrapping_test flag).mpr h
  have bound := flag.isLt
  have heq : (flag + 1).toInt - 1 = flag.toInt := by
    unfold available at h
    simp only [BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide, BitVec.toNat_add,
      show (1 : BitVec 64).toNat = 1 by rfl, decide_eq_true_eq] at h ⊢
    split <;> split <;> omega
  exact ⟨pos, heq, heq.symm ▸ h.1, by rw [heq]; have := h.2; omega⟩

/-- Characterize the call and both visible borrow counts before projecting errors. -/
theorem observation (flag : BitVec 64) (ledger : Option L) :
    production flag ledger =
      if available flag then
        match ledger with
        | some li => ⟨.read li, flag + 1, flag⟩
        | none => ⟨.err "Context" "InternalError" "missing ledger info", flag + 1, flag⟩
      else ⟨.error "Context" "InternalError" "host.0.ledger.try_borrow failed", flag, flag⟩ := by
  simp only [production, wrapping_test, BitVec.add_sub_cancel]
  split <;> cases ledger <;> rfl

theorem restored (flag : BitVec 64) (ledger : Option L) :
    (production flag ledger).after = flag := by
  rw [observation]
  split <;> cases ledger <;> rfl

/-- A non-unwinding read-only getter and diagnostics can inspect the held
    count, and diagnostics can change S. They cannot change the ledger cell
    or leak its borrow guard in this interface. -/
def execute (frame : Frame L S) (k : L → A)
    (report : Callback L → Frame L S → E × S) : Except E A × Frame L S :=
  let step := production frame.flag frame.ledger
  let post := {frame with flag := step.after}
  match step.action with
  | .read li => (.ok (k li), post)
  | action =>
    let (err, rest) := report action {frame with flag := step.during}
    (.error err, {post with rest})

theorem refinement (frame : Frame L S) (k : L → A)
    (report : Callback L → Frame L S → E × S) :
    let busy := report (.error "Context" "InternalError" "host.0.ledger.try_borrow failed") frame
    let missing := report (.err "Context" "InternalError" "missing ledger info")
      {frame with flag := frame.flag + 1}
    execute frame k report =
      (run frame.flag frame.ledger busy.1 missing.1 k,
        if available frame.flag then
          match frame.ledger with
          | some _ => frame
          | none => {frame with rest := missing.2}
        else {frame with rest := busy.2}) := by
  cases frame with
  | mk flag ledger rest =>
    by_cases ok : available flag <;> cases ledger <;> simp [execute, observation, run, ok]

end LedgerBorrow
#assert_module_standard_axioms
#emit_soroban_theorem_type LedgerBorrow.release_safe
#emit_soroban_theorem_type LedgerBorrow.observation
#emit_soroban_theorem_type LedgerBorrow.restored
#emit_soroban_theorem_type LedgerBorrow.refinement
