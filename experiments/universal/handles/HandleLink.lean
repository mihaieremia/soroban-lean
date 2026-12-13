import Machine
import Balance

namespace SorobanUniversal.Sequence.Represented
open HostHandles LiveSchedule

variable {S : Type}

theorem restore_balance (p : List Event) (hp : p ∈ paths)
    (s : Machine S) (w : World S) (live : Live s) (room : s.hostStrong (root s) ≠ limit) :
    let middle := fun h => (restore {s with hostStrong := h} w).hostStrong
    root (restore s w) = root s ∧
    HostHandles.run p s.hostStrong (root s) middle = .normal (restore s w).hostStrong :=
  ⟨rfl, neutral p hp s.hostStrong (root s) live.1 room⟩

end SorobanUniversal.Sequence.Represented
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Represented.restore_balance
