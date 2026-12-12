import Exercise

theorem counterexample : ¬ Exercise.unchanged := by
  intro unchanged
  have zero := unchanged 0
  exact Nat.noConfusion zero
