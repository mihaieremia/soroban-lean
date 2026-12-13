import Branches

namespace Failure
open Aeneas Aeneas.Std srbl_failure soroban_env_host.host.error

variable {H D S E : Type}

/-- From dispatch.rs: the Escalate adapter includes the host diagnostic
emission and HostError -> Trap conversion. The callback does not pop frames. -/
abbrev Escalate (S E : Type) := U64 → S → E × S

def deliver (tail : Tail) (escalate : Escalate S E) (caller refill : Attempt S E)
    (error : HostError D) (state : S) : Option E × S :=
  let (trap, t) := escalate error.error state
  tail.run caller refill trap t

/-- All four copies of the error branch in the structured callback return
the last failure with its own post-state. Neither charge nor rollback is
inferred from a trap. The adapters supply any effects of called methods. -/
theorem precedence (tail : Tail) (site : tail ∈ extracted)
    (escalate : Escalate S E) (caller refill : Attempt S E)
    (error : HostError D) (state : S) :
    deliver tail escalate caller refill error state =
    let (bodyTrap, u) := escalate error.error state
    match caller u with
    | (some callerTrap, v) => (some callerTrap, v)
    | (none, v) =>
      match refill v with
      | (some fuelTrap, w) => (some fuelTrap, w)
      | (none, w) => (some bodyTrap, w) := by
  simp [extracted] at site
  subst tail
  unfold deliver
  cases escalate error.error state with
  | mk pending u =>
    simp only [Tail.run]
    cases caller u with
    | mk r v =>
      cases r with
      | some => rfl
      | none =>
        cases h₃ : refill v with
        | mk b w => cases b <;> simp only [h₃, Tail.run.resume]

/-- The production operation invoked before the Err branch leaves exactly
the error whose underlying bits the diagnostic adapter receives. -/
theorem body_trap (tail : Tail) (site : tail ∈ extracted)
    (escalate : Escalate S E) (caller refill : Attempt S E)
    (host : H) (error : HostError D) (state : S)
    (bodyTrap : E) (u v w : S)
    (emit : escalate error.error state = (bodyTrap, u))
    (available : caller u = (none, v))
    (replenished : refill v = (none, w)) :
    (augment (T := U64) host (.Err error) = .ok (.Err error)) ∧
    deliver tail escalate caller refill error state = (some bodyTrap, w) := by
  refine ⟨augment_identity _ _, ?_⟩
  rw [precedence tail site]
  simp only [emit, available, replenished]

/-- Every state component preserved by the three adapters remains preserved
even if access or refill fails. Other state, notably charges, may change. -/
theorem frame {A : Type} (observe : S → A) (tail : Tail) (site : tail ∈ extracted)
    (escalate : Escalate S E) (caller refill : Attempt S E)
    (onError : ∀ e s, observe (escalate e s).2 = observe s)
    (onCaller : ∀ s, observe (caller s).2 = observe s)
    (onRefill : ∀ s, observe (refill s).2 = observe s)
    (error : HostError D) (state : S) :
    observe (deliver tail escalate caller refill error state).2 = observe state := by
  rw [precedence tail site]
  have h := onError error.error state
  cases h₁ : escalate error.error state with
  | mk trap u =>
    have j := onCaller u
    cases h₂ : caller u with
    | mk a v =>
      have k := onRefill v
      cases h₃ : refill v with
      | mk b w =>
        simp only [h₁, h₂, h₃] at h j k
        cases a <;> cases b <;> simp only [h₂, h₃, h, j, k]

end Failure
#assert_module_standard_axioms
#emit_soroban_theorem_type Failure.precedence
#emit_soroban_theorem_type Failure.body_trap
#emit_soroban_theorem_type Failure.frame
