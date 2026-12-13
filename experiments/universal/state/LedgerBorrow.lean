import SorobanLean.ProofAudit

namespace LedgerBorrow

/-- On the pinned x86_64 host, core::cell::BorrowCounter is isize.
A shared borrow is refused during exclusive access or at saturation. -/
def available (flag : BitVec 64) : Prop := 0 ≤ flag.toInt ∧ flag.toInt < 2^63 - 1

instance (flag : BitVec 64) : Decidable (available flag) := by
  unfold available
  infer_instance

/-- Result projection at the getter boundary. Errors can carry diagnostics. -/
def run {L E A : Type} (flag : BitVec 64) (ledger : Option L)
    (busy missing : E) (k : L → A) : Except E A :=
  if available flag then
    match ledger with
    | none => .error missing
    | some li => .ok (k li)
  else .error busy

theorem wrapping_test (flag : BitVec 64) :
    0 < (flag + 1).toInt ↔ available flag := by
  unfold available
  simp only [BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide, BitVec.toNat_add,
    decide_eq_true_eq]
  have h := flag.isLt
  simp only [show (1 : BitVec 64).toNat = 1 by rfl]
  split <;> split <;> omega

/-- The two failure paths call different production methods. -/
inductive Callback (L : Type) where
  | read (ledger : L)
  | error (kind code message : String)
  | err (kind code message : String)

structure Observation (L : Type) where
  action : Callback L
  during : BitVec 64
  after : BitVec 64

/-- S is everything outside the ledger cell, including error diagnostics. -/
structure Frame (L S : Type) where
  flag : BitVec 64
  ledger : Option L
  rest : S

end LedgerBorrow
#assert_module_standard_axioms
#emit_soroban_theorem_type LedgerBorrow.wrapping_test
