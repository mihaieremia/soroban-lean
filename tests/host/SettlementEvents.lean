import SorobanLean.SDK.SettlementEvents

namespace SettlementEventTests

open SorobanLean.Host SorobanLean.SDK.RecordAccounting SorobanLean.SDK.SettlementEvents

def a : RuntimeVal := .u32 1
def b : RuntimeVal := .u32 2
def zero : Position := ⟨⟨0, by decide⟩, 0⟩
def seed : World :=
  ⟨[(a, codec.encode zero), (b, codec.encode zero)], ⟨fun _ => 0, fun _ => 20⟩⟩

def inputs : List (Request × Bool) :=
  [(⟨a, .deposit 7⟩, true), (⟨a, .withdraw 1⟩, false),
   (⟨b, .deposit 3⟩, true), (⟨a, .withdraw 8⟩, true),
   (⟨b, .checkpoint 12⟩, true), (⟨a, .withdraw 2⟩, true)]

def es := events (journal [a, b] seed inputs)

#guard es.map Event.movement == [7, 3, 0, -2]
#guard es.map Event.balanceAfter == [7, 3, 3, 5]
#guard net a es == 5
#guard net b es == 3
#guard net (.u32 3) es == 0

example (q : RuntimeVal) : ¬ valid (fun _ => 0) [⟨q, 7, 6⟩] := by
  simp [valid]

example {assets s xs t} (trace : Trace assets s xs t)
    (ok : Reconciled assets s) (q : RuntimeVal) (flat : net q (events xs) = 0) :
    t.holdings q = s.holdings q := by
  rw [(audit trace ok).2 q, flat, Int.add_zero]

end SettlementEventTests
#assert_module_standard_axioms
