import FeeCases

open FeeExport Aeneas

/-- External observation of the fresh instance, including memory outside the frame.
    The read-back ABI is the first relative vector in protocol 28. -/
theorem fee_export_observation {σ : Type} (state : σ) (memory : Memory)
    (amount requested : Std.U32) :
    ∃ (net charged : Std.U32) (after : World σ),
      invoke pinned (initial state memory) (FeeWords.encode amount) (FeeWords.encode requested) =
        some (75, after) ∧
      after.vector = some (FeeWords.encode net, FeeWords.encode charged) ∧
      charged.val = min amount.val requested.val ∧
      net.val + charged.val = amount.val ∧
      after.application = state ∧ after.sp = BitVec.ofNat 32 1048576 ∧
      ∀ i, i < 1048552 ∨ 1048568 ≤ i → after.memory i = memory i := by
  obtain ⟨net, charged, run, total, cap⟩ := split_correct state memory amount requested
  refine ⟨net, charged, _, run, rfl, cap, total, rfl, rfl, ?_⟩
  exact outside memory _

#audit_soroban_theorem FeeExport.split_correct
#audit_local_soroban_theorem fee_export_observation
#emit_soroban_theorem_type fee_export_observation
#assert_module_standard_axioms
