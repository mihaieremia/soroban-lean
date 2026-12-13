import Generated
import Normal

namespace CallbackOperands
open CallerSelect
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
variable {S H C E T : Type}

theorem observations (o : Ops S H C E T) (caller : C) (initial : S) :
    let x := generated o caller initial
    execute x.observed Projected.program = x.outcome := by
  exact Execution.agree _ (by rfl) _ (by intros; rfl)

theorem disposition (o : Ops S H C E T) (caller : C) (initial : S) :
    let x := generated o caller initial
    x.outcome = expected x.observed := by
  exact (observations o caller initial).symm.trans (selected _)

set_option backward.isDefEq.respectTransparency false

theorem result_eq (o : Ops S H C E T) (caller : C) (initial : S) :
    (generated o caller initial).result = normal o caller initial := by
  simp only [generated, normal, afterEntry, afterGetter, process, deliver]
  repeat' first | (simp only [*, Execution.result]) | split

theorem success (o : Ops S H C E T) (caller : C) (initial : S) :
    let x := generated o caller initial
    (normal o caller initial).1.isOk = true ↔ (expected x.observed).2 = .success := by
  rw [← result_eq]
  exact ((generated o caller initial).ok).trans (by rw [disposition o caller initial])

theorem lookup (o : Ops S H C E T) (caller : C) (initial : S) :
    let x := generated o caller initial
    CallerFlow.Step.lookup ∈ x.outcome.1 ↔ reaches x.observed = true := by
  dsimp only
  rw [← observations o caller initial]
  exact CallerSelect.lookup _

end CallbackOperands
#assert_module_standard_axioms
#emit_soroban_theorem_type CallbackOperands.observations
#emit_soroban_theorem_type CallbackOperands.disposition
#emit_soroban_theorem_type CallbackOperands.result_eq
#emit_soroban_theorem_type CallbackOperands.success
#emit_soroban_theorem_type CallbackOperands.lookup
