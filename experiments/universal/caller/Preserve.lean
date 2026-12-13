import Flow
import Loan

namespace CallerProof
open Aeneas Aeneas.Std srbl_host30 srbl_loan
open srbl_loan.soroban_env_common.vmcaller_env.VmCaller
open srbl_host30.soroban_env_host.ledger_info
open srbl_host30.soroban_env_host.host.VmCallerEnvHostHostHostError.get_ledger_sequence.closure.Insts
set_option linter.concreteInstances false
variable [C : CallerModel] [G : GetterTypes] [E : Errors] [F : @Factory E]

def restore (c : C.value) (r : core.result.Result C.value E.value) : Option C.value :=
  some (match r with | .Ok updated => updated | .Err _ => c)

theorem try_some (c : C.value) :
    try_mut (T := G.host) (some c) = .ok (.Ok c, restore c) := by
  simp only [try_mut, Result.ok.injEq, Prod.mk.injEq, true_and]
  funext r
  cases r <;> rfl

omit G F in
theorem writeback (c updated : C.value) :
    restore (E := E) c (.Ok updated) = some updated := by rfl

def through [A : @LedgerAccess G] (host : G.host) (c : C.value) :
    Result (core.result.Result U64 G.error × core.result.Result C.value E.value ×
            (core.result.Result C.value E.value → Option C.value)) := do
  let result ← getter host (some c)
  let access ← try_mut (T := G.host) result.2.1
  Result.ok (result.1, access.1, access.2)

theorem preserved [A : @LedgerAccess G] (host : G.host) (c : C.value) :
    through host c = (do
      let r ← A.run CoreOpsFunctionFnOnceTupleShared0LedgerInfoResultU32ValHostError host ()
      Result.ok (r, core.result.Result.Ok c, restore c)) := by
  simp only [through, HostGetter.getter_unfold, Aeneas.Std.bind_assoc, try_some, bind_ok]

theorem lookup (read : G.host → Except G.error LedgerInfo) (host : G.host) (c : C.value) :
    @through C G E F (HostGetter.access read) host c =
      .ok (HostGetter.outcome (read host), .Ok c, restore c) := by
  simp only [through, HostGetter.getter_correct, try_some, bind_ok]

open CallerFlow CallerFlow.Step

def reaching : List Step :=
  [moveCaller, someCaller, wrap, borrow, reborrow, invokeGetter, borrowForLookup, Step.lookup]

omit C G E F in
theorem ordering (p : List Step) (n : Nat) (path : (p,n) ∈ traces) (reaches : Step.lookup ∈ p) :
    p = reaching := by
  simp [traces] at path
  rcases path with h | h | h <;> rcases h with ⟨rfl, _⟩ <;> first | rfl | simp at reaches

def shadow [A : @LedgerAccess G] (host : G.host) (caller : C.value) (p : List Step) :
    Option (Result (core.result.Result U64 G.error × core.result.Result C.value E.value ×
            (core.result.Result C.value E.value → Option C.value))) :=
  match p with
  | [moveCaller, someCaller, wrap, borrow, reborrow, invokeGetter, borrowForLookup, Step.lookup] =>
    some (through host caller)
  | _ => none

theorem dispatch_lookup (read : G.host → Except G.error LedgerInfo) (host : G.host)
    (caller : C.value) (p : List Step) (n : Nat) (path : (p,n) ∈ traces) (reaches : Step.lookup ∈ p) :
    @shadow C G E F (HostGetter.access read) host caller p =
      some (.ok (HostGetter.outcome (read host), .Ok caller, restore caller)) := by
  rw [ordering p n path reaches]
  exact congrArg some (lookup read host caller)

end CallerProof
#assert_module_standard_axioms
#emit_soroban_theorem_type CallerProof.try_some
#emit_soroban_theorem_type CallerProof.writeback
#emit_soroban_theorem_type CallerProof.preserved
#emit_soroban_theorem_type CallerProof.lookup
#emit_soroban_theorem_type CallerProof.ordering
#emit_soroban_theorem_type CallerProof.dispatch_lookup
