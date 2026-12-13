import DiagnosticProjection

namespace Failure.Diagnostic
open Aeneas Aeneas.Std srbl_failure soroban_env_host.host.error

variable {S H D : Type}

/-- Every projection has the original payload and no snapshot, even after
a failed borrow or a partially charged diagnostic. -/
theorem preserve (ops : Ops S) (host : H) (code : U64) (s : S) :
    run (D := D) ops build push host code s =
      .ok (⟨code, none⟩, debug ops (attempt ops build push) s) := by
  rw [run, Failure.from_error, bind_ok, debug]
  cases ops.debug s with
  | mk allowed t =>
    cases allowed with
    | false => rfl
    | true =>
      cases h : attempt ops build push t with
      | mk emit u => simp only [h, Failure.no_debug_info, bind_ok]; rfl

theorem busy (ops : Ops S) (host : H) (code : U64) (s t u : S)
    (enabled : ops.debug s = (true, t)) (unavailable : ops.borrowEvents t = (false, u)) :
    run (D := D) ops build push host code s =
      .ok (⟨code, none⟩, false, ops.restore u) := by
  rw [preserve]
  simp [debug, enabled, attempt, unavailable]

theorem skipped (ops : Ops S) (host : H) (code : U64) (s t : S)
    (disabled : ops.debug s = (false, t)) :
    run (D := D) ops build push host code s =
      .ok (⟨code, none⟩, false, t) := by
  rw [preserve]
  simp [debug, disabled]

theorem build_order :
    build ++ push = [.symbol, .contract, .topics, .bytes, .string, .arguments, .allocation, .charge] :=
  rfl

theorem failed_build (ops : Ops S) (s t u : S) (enabled : ops.debug s = (true, t))
    (charge : steps ops build t = (false, u)) :
    record ops build push s = (false, ops.restore u) := by
  simp [record, debug, enabled, charge]

theorem charged_attempt (ops : Ops S) (s t u v w : S)
    (enabled : ops.debug s = (true, t)) (built : steps ops build t = (true, u))
    (recording : ops.debug u = (true, v)) (charged : ops.stage .charge v = (true, w)) :
    record ops build push s = (true, ops.restore (ops.restore w)) := by
  simp [record, debug, enabled, built, recording, push, steps, charged]

end Failure.Diagnostic
#assert_module_standard_axioms
#emit_soroban_theorem_type Failure.Diagnostic.preserve
#emit_soroban_theorem_type Failure.Diagnostic.busy
#emit_soroban_theorem_type Failure.Diagnostic.skipped
#emit_soroban_theorem_type Failure.Diagnostic.build_order
#emit_soroban_theorem_type Failure.Diagnostic.failed_build
#emit_soroban_theorem_type Failure.Diagnostic.charged_attempt
