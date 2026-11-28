import Std

namespace SorobanLean.Host.Transaction

/-- Commit the returned state on success. On failure, retain the input state.
    The state argument describes effects that roll back. Resource charges can
    be accounted for outside that state. -/
def step (invoke : σ → α → Except ε (β × σ)) (state : σ) (request : α) :
    Except ε β × σ :=
  match invoke state request with
  | .ok (value, next) => (.ok value, next)
  | .error error => (.error error, state)

def run (invoke : σ → α → Except ε (β × σ)) :
    σ → List α → List (Except ε β) × σ
  | state, [] => ([], state)
  | state, request :: rest =>
    let (result, next) := step invoke state request
    let (results, finalState) := run invoke next rest
    (result :: results, finalState)

theorem step_error (invoke : σ → α → Except ε (β × σ)) (state : σ) (request : α)
    (error : ε) (failed : invoke state request = .error error) :
    step invoke state request = (.error error, state) := by
  simp [step, failed]

theorem step_ok (invoke : σ → α → Except ε (β × σ)) (state next : σ) (request : α)
    (value : β) (succeeded : invoke state request = .ok (value, next)) :
    step invoke state request = (.ok value, next) := by
  simp [step, succeeded]

theorem run_append (invoke : σ → α → Except ε (β × σ)) (state : σ) (a b : List α) :
    run invoke state (a ++ b) =
      let (first, middle) := run invoke state a
      let (second, finalState) := run invoke middle b
      (first ++ second, finalState) := by
  induction a generalizing state with
  | nil => simp [run]
  | cons request rest ih =>
    simp only [List.cons_append, run]
    cases h : step invoke state request with
    | mk result next =>
      rw [ih next]

theorem run_failed_head (invoke : σ → α → Except ε (β × σ))
    (state : σ) (request : α) (rest : List α) (error : ε)
    (failed : invoke state request = .error error) :
    run invoke state (request :: rest) =
      (.error error :: (run invoke state rest).1, (run invoke state rest).2) := by
  simp [run, step_error invoke state request error failed]

theorem run_preserves (invoke : σ → α → Except ε (β × σ)) (invariant : σ → Prop)
    (preserves : ∀ state request value next,
      invariant state → invoke state request = .ok (value, next) → invariant next)
    (state : σ) (initial : invariant state) (requests : List α) :
    invariant (run invoke state requests).2 := by
  induction requests generalizing state with
  | nil => exact initial
  | cons request rest ih =>
    cases h : invoke state request with
    | error error => simpa [run, step, h] using ih state initial
    | ok pair =>
      obtain ⟨value, next⟩ := pair
      have nextInvariant := preserves state request value next initial h
      simpa [run, step, h] using ih next nextInvariant

end SorobanLean.Host.Transaction
