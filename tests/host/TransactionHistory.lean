import SorobanLean.Host.TransactionHistory

namespace TransactionHistoryTests

open SorobanLean.Host SorobanLean.Host.LedgerState SorobanLean.Host.TransactionHistory

def ctx : Context :=
  { storage := ⟨1, fun _ => some .readWrite, 119, 199⟩, source := 4 }

def initial : State :=
  { store := fun _ => none
    auth := SourceAccountAuth.State.start 4 ⟨1, "start", []⟩ []
    contractTtl := fun _ => none
    events := #[] }

def slot := ctx.storage.slot .persistent (.u32 1)

/-- A journal entry updates a persistent cell and publishes an event.
The second component controls whether the body subsequently rejects. -/
def entry (r : BitVec 32 × Bool) : Dispatch.Action Unit := do
  Dispatch.Action.put ctx .persistent (.u32 1) (.u32 r.1)
  Dispatch.Action.publish ctx [] (.u32 r.1)
  if r.2 then Dispatch.Action.fail (.contractError 17)
  else pure ()

theorem write (s : State) (r : BitVec 32 × Bool) (x : Unit) (t : State)
    (h : (entry r).run s = (.ok x, t)) :
    Storage.valueAt t.store slot = some (.u32 r.1) ∧
    ∀ other, other ≠ slot → t.store other = s.store other := by
  unfold entry at h
  obtain ⟨_, mid, first, rest⟩ := TransactionLaws.bind_success.mp (TransactionLaws.commit h)
  obtain ⟨_, _, pub, last⟩ := TransactionLaws.bind_success.mp (TransactionLaws.commit rest)
  have heq : t.store = mid.store := by
    cases pub
    split at last <;> cases last
    rfl
  rw [heq]
  simp only [Dispatch.Action.put] at first
  split at first
  · cases first
  · cases first
    rename_i ok
    exact ⟨(TransactionLaws.put_effect ok).1, (TransactionLaws.put_effect ok).2.2⟩

def update (_ : Option RuntimeVal) (r : BitVec 32 × Bool) (_ : Unit) := some (RuntimeVal.u32 r.1)

/-- From any initial state, the observable value is the last committed
entry, or the initial value if every request failed. -/
theorem last_committed (s : State) (xs : List (BitVec 32 × Bool)) :
    Storage.valueAt (run entry s xs).2.store slot =
      (run entry s xs).1.foldl (accumulate update) (Storage.valueAt s.store slot) :=
  run_relates entry update (fun v t => Storage.valueAt t.store slot = v)
    (fun _ a r x b _ h => (write a r x b h).1)
    (fun _ _ _ prev h => by rw [h.store, prev]) _ s rfl xs

theorem untouched (s : State) (xs : List (BitVec 32 × Bool)) (other) (hne : other ≠ slot) :
    (run entry s xs).2.store other = s.store other :=
  run_frame entry other (fun a r x b h => (write a r x b h).2 other hne) s xs

/-- The SDK-visible projection follows the same frame proof for ordinary keys. -/
theorem visible (s : State) (xs : List (BitVec 32 × Bool)) :
    let t := (run entry s xs).2
    let other := ctx.storage.slot .persistent (.u32 2)
    projectStorage t.contractTtl t.store other = projectStorage s.contractTtl s.store other := by
  apply visible_frame entry _ rfl
  intro r a b v h
  exact (write a r v b h).2 _ (by simp [slot, Storage.Context.slot])

def batch : List (BitVec 32 × Bool) := [(7, false), (8, true), (9, false), (10, true)]

theorem alternating :
    let (rs, t) := run entry initial batch
    rs.map Prod.snd = [.ok (), .error (.contractError 17), .ok (), .error (.contractError 17)] ∧
    Storage.valueAt t.store slot = some (.u32 9) ∧
    t.events.toList.map (·.inSuccessfulCall) = [true, false, true, false] ∧
    (Events.Buffer.contractEvents t.events).map (·.data) = [.u32 7, .u32 9] :=
  ⟨rfl, (last_committed initial batch).trans (by rfl), rfl, rfl⟩

end TransactionHistoryTests
#assert_module_standard_axioms
