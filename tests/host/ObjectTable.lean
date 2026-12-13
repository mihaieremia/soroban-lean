import SorobanLean.Host.ObjectTable
open SorobanLean.Host GuestAbi ObjectTable Value

namespace ObjectTableTests

def leaf : RuntimeVal := .u64 38
def vec : RuntimeVal := .vector [leaf, leaf]
def key := fromU32 9
def record : RuntimeVal := .map [(.u32 9, vec)]
def leafSlot := Slot.scalar leaf
def vecSlot := Slot.vector [absolute 0 64, absolute 0 64]
def mapSlot := Slot.map [(key, absolute 1 75)]
def start : Frame := {}
def loaded := push (push (push start leaf) vec) record

theorem nested : Related [leafSlot, vecSlot, mapSlot] loaded := by
  have a : Related [leafSlot] (push start leaf) :=
    .append (.empty []) (.scalar rfl (by decide) (by decide)) (by decide)
  have b : Related [leafSlot, vecSlot] (push (push start leaf) vec) :=
    .append a (.vector (.cons rfl (.cons rfl .nil))) (by decide)
  exact .append b (.map (.cons rfl (.cons rfl .nil))) (by decide)

example : ∃ s, [leafSlot, vecSlot, mapSlot][2]? = some s ∧ Represents loaded s record :=
  (nested.lookup_iff 2 record).mp rfl

example : Related [leafSlot, vecSlot, mapSlot] {loaded with relative := [absolute 2 76]} :=
  nested.reframe [absolute 2 76]

-- A forward reference cannot establish the representation predicate.
example : ¬ Represents start vecSlot vec := by
  intro invalid
  cases invalid with
  | vector r =>
    cases r with
    | cons h _ =>
      change (Except.error HostError.invalidValue : Except HostError RuntimeVal) = .ok leaf at h
      cases h

example : check loaded (absolute 1 76) = .error .invalidValue := rfl
example : (visit Meter.defaults Meter.initial [leafSlot] (absolute 0 64)).1 = .ok leafSlot := rfl
example : (visit Meter.defaults Meter.initial [leafSlot] (packFields 0 0 64)).1 =
    .error (.hostError 4 7) := rfl
example : (visit Meter.defaults Meter.initial [leafSlot] (absolute 1 64)).1 =
    .error .invalidValue := rfl

-- Default allocation consumes 442 CPU and 80 memory. CPU failure stops
-- before touching memory. Memory failure retains the charged CPU.
def limited (cpu mem : UInt64) : Budget.State := ⟨{limit := cpu}, {limit := mem}⟩
example : add Meter.defaults (limited 442 80) [leafSlot] leafSlot =
    (.ok (absolute 1 64), [leafSlot, leafSlot], ⟨⟨442, 442, 442⟩, ⟨80, 80, 80⟩⟩) := rfl
example : add Meter.defaults (limited 441 80) [leafSlot] vecSlot =
    (.error (.hostError 7 5), [leafSlot], ⟨⟨441, 442, 442⟩, ⟨80, 0, 0⟩⟩) := rfl
example : add Meter.defaults (limited 442 79) [leafSlot] vecSlot =
    (.error (.hostError 7 5), [leafSlot], ⟨⟨442, 442, 442⟩, ⟨79, 80, 80⟩⟩) := rfl
example : visit Meter.defaults (limited 59 0) [] (absolute 0 64) =
    (.error (.hostError 7 5), ⟨⟨59, 60, 60⟩, ⟨0, 0, 0⟩⟩) := rfl

end ObjectTableTests
#assert_module_standard_axioms
