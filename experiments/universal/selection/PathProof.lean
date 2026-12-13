import Projected
import Preserve
namespace CallerSelect
open CallerFlow

set_option maxHeartbeats 2000000
private def pending (result : Exit) : Code :=
  .step .borrowForLookup (.step .lookup (.branch .lookupOk
    (.branch .refillOk (.stop result) (.stop .refillFailure)) (.stop .lookupFailure)))

private def success : Code :=
  .branch .checkOk (.branch .marshalOk
    (.branch .isI64 (pending .success) (pending .badSignature))
    (.stop .marshalFailure)) (.stop .checkFailure)

private def augment : Code := .branch .augmentedOk success (pending .escalated)

private def afterGetter : Code :=
  let hook := Code.branch .exitOk augment (.stop .exitFailure)
  .branch .exitTracing (.branch .getterOk hook hook) augment

private def wrap : Code :=
  .step .moveCaller (.step .someCaller (.step .wrap (.step .borrow
    (.step .reborrow (.step .invokeGetter afterGetter)))))

private def refund : Code :=
  .branch .refundOk (.branch .chargeOk wrap (.stop .chargeFailure)) (.stop .refundFailure)

theorem graph : Projected.program =
    .branch .entryTracing (.branch .entryOk refund (.stop .entryFailure)) refund := by rfl

private theorem pending_eq (t : Inputs) (e : Exit) :
    execute t (pending e) =
      ([.borrowForLookup, .lookup], (finish t e).2) := by
  cases h : t .lookupOk <;> cases g : t .refillOk <;>
    simp [execute, pending, finish, h, g]

private theorem wrap_eq (t : Inputs) :
    execute t wrap =
      if t .exitTracing && !t .exitOk then (construct, .exitFailure)
      else if !t .augmentedOk then finish t .escalated
      else if !t .checkOk then (construct, .checkFailure)
      else if !t .marshalOk then (construct, .marshalFailure)
      else finish t (if t .isI64 then .success else .badSignature) := by
  simp only [wrap, afterGetter, augment, success, execute, pending_eq, ite_self]
  split_ifs <;> simp_all [finish, access, construct]

theorem selected (t : Inputs) : execute t Projected.program = expected t := by
  rw [graph]
  simp only [refund, execute, wrap_eq, expected]
  cases h : t .entryTracing <;> cases g : t .entryOk <;>
    cases r : t .refundOk <;> cases c : t .chargeOk <;> simp

theorem construction (t : Inputs) :
    Step.wrap ∈ (execute t Projected.program).1 ↔ constructed t = true := by
  rw [selected]
  unfold expected
  split_ifs <;> simp_all [constructed, construct, finish, access] <;> grind

theorem lookup (t : Inputs) :
    Step.lookup ∈ (execute t Projected.program).1 ↔ reaches t = true := by
  rw [selected]
  unfold expected
  split_ifs <;> simp_all [constructed, reaches, construct, finish, access] <;> grind

theorem path (t : Inputs) :
    ∃ n, ((execute t Projected.program).1, n) ∈ traces := by
  rw [selected]
  unfold expected
  split_ifs <;> simp [traces, construct, finish, access]

theorem early (t : Inputs) :
    reaches t = false ↔ (execute t Projected.program).2 ∈
      [Exit.entryFailure, .refundFailure, .chargeFailure, .exitFailure, .checkFailure, .marshalFailure] := by
  rw [selected]
  unfold expected
  split_ifs <;> simp_all [constructed, reaches, finish] <;> split_ifs <;> simp_all <;> grind

open srbl_host30 srbl_loan srbl_host30.soroban_env_host.ledger_info
set_option linter.concreteInstances false

theorem initialized [C : CallerModel] [G : GetterTypes] [E : Errors] [F : @Factory E]
    (read : G.host → Except G.error LedgerInfo) (host : G.host) (caller : C.value)
    (t : Inputs) (h : reaches t = true) :
    @CallerProof.shadow C G E F (HostGetter.access read) host caller (execute t Projected.program).1 =
      some (.ok (HostGetter.outcome (read host), .Ok caller, CallerProof.restore caller)) := by
  obtain ⟨n, hn⟩ := path t
  exact CallerProof.dispatch_lookup read host caller _ n hn ((lookup t).mpr h)

end CallerSelect
#assert_module_standard_axioms
#emit_soroban_theorem_type CallerSelect.selected
#emit_soroban_theorem_type CallerSelect.construction
#emit_soroban_theorem_type CallerSelect.lookup
#emit_soroban_theorem_type CallerSelect.path
#emit_soroban_theorem_type CallerSelect.early
#emit_soroban_theorem_type CallerSelect.initialized
