import SorobanLean.Wasm.VM

namespace SorobanLean.Wasm.VM

abbrev Result := Except Trap (Option Value)

/-- Actual evaluator transitions, with a step count for connecting to the
    executable runner. Stopping at the runner's fuel limit is not a VM step. -/
inductive Terminates (step : State σ → Step σ) : State σ → Nat → Result → State σ → Prop
  | done : step initial = .done result final → Terminates step initial 1 result final
  | next : step initial = .next middle → Terminates step middle count result final →
      Terminates step initial (count + 1) result final

theorem Terminates.positive {step : State σ → Step σ}
    (execution : Terminates step initial count result final) : 0 < count := by
  cases execution <;> omega

/-- The existing runner agrees with any terminal derivation as soon as its
    proof-search bound is large enough, including for trap outcomes. -/
theorem Terminates.run_eq {m : Module} {host : Host σ} {limits : LimitsConfig}
    (execution : Terminates (VM.step m host limits) initial count result final)
    (enough : count ≤ fuel) :
    run m host limits fuel initial = (result, final) := by
  induction execution generalizing fuel with
  | done stopped =>
    cases fuel with
    | zero => omega
    | succ fuel => simp [run, stopped]
  | next advanced rest ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [run, advanced]
      exact ih (by omega)

/-- A runner result other than its fuel-limit error witnesses a genuine
    terminal derivation. Some host implementations may themselves return
    outOfFuel, so the reverse direction uses the derivation above. -/
theorem terminates_of_run {m : Module} {host : Host σ} {limits : LimitsConfig}
    (completed : run m host limits fuel initial = (result, final))
    (notLimit : result ≠ .error .outOfFuel) :
    ∃ count ≤ fuel, Terminates (VM.step m host limits) initial count result final := by
  induction fuel generalizing initial with
  | zero =>
    simp [run] at completed
    exact False.elim (notLimit completed.1.symm)
  | succ fuel ih =>
    rw [run] at completed
    cases transition : VM.step m host limits initial with
    | next middle =>
      rw [transition] at completed
      obtain ⟨count, bound, remainder⟩ := ih completed
      exact ⟨count + 1, by omega, .next transition remainder⟩
    | done value returned =>
      rw [transition] at completed
      cases completed
      exact ⟨1, by omega, .done transition⟩

theorem Terminates.deterministic {m : Module} {host : Host σ} {limits : LimitsConfig}
    (first : Terminates (VM.step m host limits) initial n result final)
    (second : Terminates (VM.step m host limits) initial k result' final') :
    result = result' ∧ final = final' := by
  have one := first.run_eq (Nat.le_max_left n k)
  have two := second.run_eq (Nat.le_max_right n k)
  exact Prod.mk.inj (one.symm.trans two)

/-- A finite sequence of nonterminal evaluator steps. Native lowering may
    combine multiple modeled operations or advance without a modeled step. -/
inductive Advances (step : State σ → Step σ) : State σ → State σ → Prop
  | refl : Advances step state state
  | next : step initial = .next middle → Advances step middle final → Advances step initial final

/-- Join two nonterminal traces at the same intermediate machine state. -/
theorem Advances.trans {step : State σ → Step σ}
    (first : Advances step initial middle) (second : Advances step middle final) :
    Advances step initial final := by
  induction first with
  | refl => exact second
  | next transition _ ih => exact .next transition (ih second)

theorem Advances.thenTerminates {step : State σ → Step σ}
    (advancedSteps : Advances step initial middle) (tail : Terminates step middle count result final) :
    ∃ steps, Terminates step initial steps result final := by
  induction advancedSteps with
  | refl => exact ⟨count, tail⟩
  | next advanced rest ih =>
    obtain ⟨steps, execution⟩ := ih tail
    exact ⟨steps + 1, .next advanced execution⟩

/-- A finite run of an independently supplied execution semantics. The finish
    relation carries its terminal observation, including failure and effects. -/
inductive NativeTerminates (advance : α → α → Prop) (finish : α → β → Prop) : α → β → Prop
  | done : finish state outcome → NativeTerminates advance finish state outcome
  | next : advance state middle → NativeTerminates advance finish middle outcome →
      NativeTerminates advance finish state outcome

/-- The obligations for carrying a model proof to a native semantics.
    The relation on terminal observations can project object handles into
    values and compare committed storage, events, and resource accounting. -/
structure ForwardSimulation (advance : α → α → Prop) (finish : α → β → Prop)
    (step : State σ → Step σ) (related : α → State σ → Prop)
    (observes : β → Result → State σ → Prop) : Prop where
  advance_matches : ∀ {before after model}, advance before after → related before model →
    ∃ next, Advances step model next ∧ related after next
  finish_matches : ∀ {before outcome model}, finish before outcome → related before model →
    ∃ count result final, Terminates step model count result final ∧ observes outcome result final

theorem ForwardSimulation.transport {advance : α → α → Prop} {finish : α → β → Prop}
    {step : State σ → Step σ} {related : α → State σ → Prop}
    {observes : β → Result → State σ → Prop}
    (simulation : ForwardSimulation advance finish step related observes)
    (execution : NativeTerminates advance finish native outcome) (initial : related native model) :
    ∃ count result final, Terminates step model count result final ∧ observes outcome result final := by
  induction execution generalizing model with
  | done finished => exact simulation.finish_matches finished initial
  | next advanced tail ih =>
    obtain ⟨next, advancedSteps, nextRelated⟩ := simulation.advance_matches advanced initial
    obtain ⟨count, result, final, execution, observed⟩ := ih nextRelated
    obtain ⟨steps, complete⟩ := advancedSteps.thenTerminates execution
    exact ⟨steps, result, final, complete, observed⟩

/-- Compare a native terminal observation against an existing finite Lean run.
    The observation is independent of the particular successful proof bound. -/
theorem ForwardSimulation.matches_completed_run {m : Module} {host : Host σ} {limits : LimitsConfig}
    {advance : α → α → Prop} {finish : α → β → Prop} {related : α → State σ → Prop}
    {observes : β → Result → State σ → Prop}
    (simulation : ForwardSimulation advance finish (VM.step m host limits) related observes)
    (initial : related native model) (execution : NativeTerminates advance finish native outcome)
    (completed : run m host limits fuel model = (result, final))
    (notLimit : result ≠ .error .outOfFuel) :
    observes outcome result final := by
  obtain ⟨_, _, modelExecution⟩ := terminates_of_run completed notLimit
  obtain ⟨_, _, _, transported, observed⟩ := simulation.transport execution initial
  obtain ⟨rfl, rfl⟩ := transported.deterministic modelExecution
  exact observed

/-- Carry a theorem of terminating model executions to native runs once the
    simulation and projection of the relevant observations have been proved. -/
theorem ForwardSimulation.sound_terminal_property
    {advance : α → α → Prop} {finish : α → β → Prop}
    {step : State σ → Step σ} {related : α → State σ → Prop}
    {observes : β → Result → State σ → Prop} {property : Result → State σ → Prop}
    {nativeProperty : β → Prop}
    (simulation : ForwardSimulation advance finish step related observes)
    (modelProof : ∀ {count result final}, Terminates step model count result final → property result final)
    (observationSound : ∀ {outcome result final}, observes outcome result final →
      property result final → nativeProperty outcome)
    (initial : related native model) (execution : NativeTerminates advance finish native outcome) :
    nativeProperty outcome := by
  obtain ⟨_, _, _, complete, observed⟩ := simulation.transport execution initial
  exact observationSound observed (modelProof complete)

end SorobanLean.Wasm.VM
