import PathProof

namespace CallbackOperands
open CallerSelect

abbrev Bits := BitVec 64

inductive WasmiValue where
  | i64 (bits : Bits)
  | other

inductive Cost where
  | dispatchHostFunction

/-- State is threaded through each invoked operation. Host, caller, host errors
    and traps are separate carriers. The lookup failure code is a raw Val. -/
structure Ops (S H C E T : Type) where
  data : C → S → H × S
  clone : H → S → H × S
  tracing_enabled : H → S → Bool × S
  trace_env_call : H → String → List Unit → S → Except E Unit × S
  return_fuel_to_host : C → H → S → Except E Unit × C × S
  charge_budget : H → Cost → Option Nat → S → Except E Unit × S
  get_ledger_sequence : H → Option C → S → Except E Bits × Option C × S
  trace_env_ret : H → String → Except E Bits → S → Except E Unit × S
  augment_err_result : H → Except E Bits → S → Except E Bits × S
  check_env_arg : Bits → H → S → Except E Bits × S
  marshal_relative_from_self : Bits → H → S → Except T WasmiValue × S
  code : E → Bits
  error : H → Bits → String → List Unit → S → E × S
  hostTrap : E → T
  lookupTrap : Bits → T
  badSignature : T
  try_mut : Option C → S → Except Bits C × S
  add_fuel_to_vm : C → H → S → Except E Unit × C × S

/-- An execution is indexed by the exact lowered control graph. A branch
    decision keeps its site and evidence of the selected continuation. -/
inductive Execution (S T : Type) : Code → Type where
  | done (bits : Bits) (state : S) : Execution S T (.stop .success)
  | failed (why : Exit) (trap : T) (state : S) (reject : why ≠ .success) :
      Execution S T (.stop why)
  | step {next : Code} (event : CallerFlow.Step) (rest : Execution S T next) :
      Execution S T (.step event next)
  | yes {a b : Code} (test : Test) (rest : Execution S T a) : Execution S T (.branch test a b)
  | no {a b : Code} (test : Test) (rest : Execution S T b) : Execution S T (.branch test a b)

variable {S T : Type} {c : Code}

deriving instance DecidableEq for CallerSelect.Test

def mentions (t : Test) : Code → Bool
  | .stop _ => false
  | .step _ k => mentions t k
  | .branch q l r => decide (q = t) || mentions t l || mentions t r

def unique : Code → Bool
  | .stop _ => true
  | .step _ k => unique k
  | .branch q l r => !mentions q l && !mentions q r && unique l && unique r

namespace Execution

def observed : {c : Code} → Execution S T c → Inputs
  | _, .done .. | _, .failed .. => fun _ => false
  | _, .step _ k => observed k
  | _, .yes t k => fun q => if t = q then true else observed k q
  | _, .no t k => fun q => if t = q then false else observed k q

def outcome : {c : Code} → Execution S T c → Outcome
  | _, .done .. => ([], .success)
  | _, .failed why .. => ([], why)
  | _, .step e k => (e :: (outcome k).1, (outcome k).2)
  | _, .yes _ k | _, .no _ k => outcome k

def result : {c : Code} → Execution S T c → Except T Bits × S
  | _, .done bits state => (.ok bits, state)
  | _, .failed _ trap state _ => (.error trap, state)
  | _, .step _ k | _, .yes _ k | _, .no _ k => result k

theorem ok (x : Execution S T c) : x.result.1.isOk = true ↔ x.outcome.2 = .success := by
  induction x with
  | done => exact iff_of_true rfl rfl
  | failed _ _ _ h => exact iff_of_false (by exact Bool.false_ne_true) h
  | step _ _ ih | yes _ _ ih | no _ _ ih => exact ih

theorem agree (x : Execution S T c) (u : unique c = true)
    (t : Inputs) (h : ∀ q, mentions q c = true → t q = x.observed q) :
    execute t c = x.outcome := by
  induction x with
  | done | failed => rfl
  | step e k ih =>
    simp only [execute, outcome, ih u h]
  | @yes a b q k ih =>
    have here := h q (by simp [mentions])
    simp only [observed, ite_true] at here
    simp only [unique, Bool.and_eq_true, Bool.not_eq_true'] at u
    rw [execute, ite_eq_left here, outcome]
    apply ih u.1.2
    intro test use
    have ne : q ≠ test := by intro eq; subst test; rw [u.1.1.1] at use; contradiction
    simpa [observed, ne] using h test (by simp [mentions, use])
  | @no a b q k ih =>
    have here := h q (by simp [mentions])
    simp only [observed, ite_true] at here
    simp only [unique, Bool.and_eq_true, Bool.not_eq_true'] at u
    rw [execute, ite_eq_right (by simp [here]), outcome]
    apply ih u.2
    intro test use
    have ne : q ≠ test := by intro eq; subst test; rw [u.1.1.2] at use; contradiction
    simpa [observed, ne] using h test (by simp [mentions, use])

end Execution
end CallbackOperands
#assert_module_standard_axioms
