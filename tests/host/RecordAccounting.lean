import SorobanLean.SDK.RecordAccounting

namespace RecordAccountingTests

open SorobanLean.Host SorobanLean.SDK SorobanLean.SDK.RecordAccounting

def asset : RuntimeVal := .u32 1
def other : RuntimeVal := .u32 2
def zero : Position := ⟨⟨0, by decide⟩, 0⟩
def seed : World :=
  ⟨[(asset, codec.encode zero), (other, codec.encode zero)], ⟨fun _ => 0, fun _ => 200⟩⟩

theorem initialized : Reconciled [asset, other] seed.view := by
  have ordered : CollectionAbi.Ordered seed.records := by
    simp only [CollectionAbi.Ordered, seed, List.pairwise_cons, List.mem_singleton,
      forall_eq, List.not_mem_nil, false_implies, implies_true, List.Pairwise.nil, and_true]
    change CollectionAbi.cmp (ε := Empty) asset other = .ok .lt
    unfold CollectionAbi.cmp asset other
    rw [ValueOrder.compareValues]
    rfl
  have observed (q : RuntimeVal) (found : MapModel.get (CollectionAbi.cmp (ε := Empty))
      seed.records q = .ok (codec.encode zero)) : lookup seed.records q = .ok (some zero) := by
    rw [lookup, Map.get, Map.try_get_present _ _ _ _ _ found, codec.roundtrip]
    rfl
  refine ⟨ordered, ?_⟩
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  have laws := Map.runtimeComparisonLaws
  rcases h with rfl | rfl
  · exact ⟨zero, observed asset (MapModel.get_by_ordered_pos (index := 0)
      ordered (by decide) laws.reflexive laws.reverse), rfl, by decide⟩
  · exact ⟨zero, observed other (MapModel.get_by_ordered_pos (index := 1)
      ordered (by decide) laws.reflexive laws.reverse), rfl, by decide⟩

theorem any_requests (xs : List (Request × Bool)) :
    Sound [asset, other] seed.tokens (xs.foldl (applyRequest [asset, other]) seed) :=
  mixed_history _ _ initialized xs

def calls : List (Request × Bool) :=
  [(⟨asset, .deposit 30⟩, true), (⟨asset, .checkpoint 7⟩, true),
   (⟨other, .deposit 50⟩, true), (⟨asset, .withdraw 12⟩, true),
   (⟨other, .withdraw 51⟩, true), (⟨asset, .deposit 100⟩, false),
   (⟨asset, .deposit 2⟩, true)]

def finalState := calls.foldl (applyRequest [asset, other]) seed

def observe (s : World) (k : RuntimeVal) : Option (Int × UInt32 × Int × Int) := do
  let some item ← (lookup s.records k).toOption | none
  return (item.amount.val, item.epoch, s.tokens.held k, s.tokens.wallet k)

#guard observe finalState asset == some (20, 7, 20, 180)
#guard observe finalState other == some (50, 0, 50, 150)
#guard (lookup [(asset, .void)] asset).toOption.isNone
#guard (update seed.records ⟨asset, .withdraw 1⟩).isNone
#guard (update seed.records ⟨asset, .deposit (2^127)⟩).isNone

end RecordAccountingTests
#assert_module_standard_axioms
