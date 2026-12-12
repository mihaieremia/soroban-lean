namespace Register

def replace (_ value : Nat) := value
def accumulate (old value : Nat) := old + value

def latest (initial : Nat) (calls : List Nat) := calls.getLast?.getD initial
def total (initial : Nat) (calls : List Nat) := initial + calls.sum

def Satisfies (update : Nat → Nat → Nat) (rule : Nat → List Nat → Nat) : Prop :=
  ∀ (initial : Nat) (calls : List Nat), calls.foldl update initial = rule initial calls

theorem replace_latest : Satisfies replace latest := by
  intro initial calls
  induction calls generalizing initial with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    cases xs <;> rfl

theorem accumulate_total : Satisfies accumulate total := by
  intro initial calls
  induction calls generalizing initial with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp [total, accumulate, Nat.add_assoc]

end Register
