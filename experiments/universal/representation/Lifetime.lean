import Machine

namespace SorobanUniversal.Sequence.Represented
variable {S : Type}

/-- Normal execution of alloc::rc::RcInnerPtr::inc_strong on a live
allocation. Zero violates assert_unchecked, wrapping to zero aborts. -/
def retain (n : BitVec 64) : Option (BitVec 64) :=
  if n = 0 then none else if n + 1 = 0 then none else some (n + 1)

/-- The fast path of Rc::drop. Zero after decrement enters drop_slow. -/
def releaseFast (n : BitVec 64) : Option (BitVec 64) :=
  if n = 0 then none else if n - 1 = 0 then none else some (n - 1)

theorem normal (n : BitVec 64) :
    (retain n >>= releaseFast) = some n ↔ n ≠ 0 ∧ n ≠ 0xffffffffffffffff := by
  have wrap : n + 1 = 0 ↔ n = 0xffffffffffffffff := by
    constructor
    · intro h
      rw [← BitVec.add_sub_cancel n 1, h]
      rfl
    · intro h; rw [h]; rfl
  have cancel : n + 1 - 1 = n := BitVec.add_sub_cancel n 1
  simp [retain]
  split <;> simp_all
  split <;> simp_all [releaseFast]

def putCount (s : Machine S) (p : HostRef) (n : BitVec 64) :=
  {s with hostStrong := fun q => if q = p then n else s.hostStrong q}

theorem count_frame (s : Machine S) (p : HostRef) (n : BitVec 64) :
    project (putCount s p n) = project s ∧
    (putCount s p n).budgetStrong = s.budgetStrong ∧
    (∀ q, q ≠ p → (putCount s p n).hostStrong q = s.hostStrong q) := by
  exact ⟨rfl, rfl, fun _ h => by simp [putCount, h]⟩

/-- External code may change observables and other counts. This premise
requires its net effect on the retained count to be zero. The destructor
uses the captured allocation even if the store has changed. -/
theorem balanced (s t : Machine S) (n : BitVec 64)
    (acquired : retain (s.hostStrong (root s)) = some n)
    (held : t.hostStrong (root s) = n) :
    let p := root s
    let final := putCount t p (s.hostStrong p)
    releaseFast (t.hostStrong p) = some (s.hostStrong p) ∧
    final.hostStrong p = s.hostStrong p ∧ project final = project t ∧
    final.budgetStrong = t.budgetStrong ∧
    (∀ q, q ≠ p → final.hostStrong q = t.hostStrong q) := by
  refine ⟨?_, by simp [putCount], count_frame t (root s) _⟩
  rw [held]
  unfold retain at acquired
  split at acquired
  · contradiction
  split at acquired
  · contradiction
  cases acquired
  have cancel : ∀ a : BitVec 64, a + 1 - 1 = a := fun a => BitVec.add_sub_cancel a 1
  simp_all [releaseFast]

/-- Surround a step such as Duties.invoke with allocation accounting.
The caller supplies the clone count condition at entry and confirms that
all callbacks returned their temporary references before destruction. -/
theorem bracket {E A : Type} (x : Step (Machine S) E A)
    (y : Step (LiveSchedule.World S) E A) (sim : Sim project x y)
    (s : Machine S) (n : BitVec 64)
    (acquired : retain (s.hostStrong (root s)) = some n)
    (held : (x (putCount s (root s) n)).2.hostStrong (root s) = n) :
    let p := root s
    let out := x (putCount s p n)
    let final := putCount out.2 p (s.hostStrong p)
    releaseFast (out.2.hostStrong p) = some (s.hostStrong p) ∧
    final.hostStrong p = s.hostStrong p ∧ (out.1, project final) = y (project s) := by
  let t := (x (putCount s (root s) n)).2
  have b := balanced s t n acquired held
  exact ⟨b.1, b.2.1, sim (putCount s (root s) n)⟩

end SorobanUniversal.Sequence.Represented
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Represented.normal
#emit_soroban_theorem_type SorobanUniversal.Sequence.Represented.count_frame
#emit_soroban_theorem_type SorobanUniversal.Sequence.Represented.balanced
#emit_soroban_theorem_type SorobanUniversal.Sequence.Represented.bracket
