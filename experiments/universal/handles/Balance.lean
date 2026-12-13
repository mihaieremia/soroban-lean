import Lifetime
import SorobanLean.ProofAudit

namespace HostHandles

def suffix : List Event → Bool
  | [.release] => true
  | .other :: rest => suffix rest
  | _ => false

def ordered : List Event → Bool
  | .load :: .clone :: tail => suffix tail
  | _ => false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem all_returns : ∀ p ∈ paths, ordered p = true := by
  apply List.all_eq_true.mp
  rfl

abbrev limit : Count := 18446744073709551615

theorem boundaries : inc 0 = .invalid ∧ inc limit = .abort 0 ∧
    dec 0 = .invalid ∧ dec 1 = .lastOwner := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem clone_live (n : Count) (live : n ≠ 0) (room : n ≠ limit) :
    inc n = .ok (n + 1) ∧ (n + 1).toNat = n.toNat + 1 := by
  have bound : n.toNat ≠ 18446744073709551615 := fun e => room (BitVec.eq_of_toNat_eq e)
  have plus : (n + 1).toNat = n.toNat + 1 := by
    rw [BitVec.toNat_add]
    change (n.toNat + 1) % 2^64 = _
    apply Nat.mod_eq_of_lt
    omega
  have pos : n + 1 ≠ 0 := by
    intro e
    rw [e] at plus
    change 0 = n.toNat + 1 at plus
    omega
  simp only [inc, ite_eq_left live, ite_eq_right pos, plus, and_self]

theorem release_live (m : Count) (owners : 2 ≤ m) :
    dec m = .ok (m - 1) ∧ (m - 1).toNat + 1 = m.toNat ∧ m - 1 ≠ 0 := by
  rw [BitVec.le_def] at owners
  change 2 ≤ m.toNat at owners
  have ge : 1 ≤ m := BitVec.le_def.mpr (show 1 ≤ m.toNat by omega)
  have good : ¬ m < 1 := by
    rw [BitVec.lt_def]
    change ¬ m.toNat < 1
    omega
  have minus : (m - 1).toNat = m.toNat - 1 := BitVec.toNat_sub_of_le ge
  have pos : m - 1 ≠ 0 := by
    intro e
    rw [e] at minus
    change 0 = m.toNat - 1 at minus
    omega
  refine ⟨?_, by omega, pos⟩
  simp only [dec, ite_eq_right good, ite_eq_right pos]

variable {R : Type} [DecidableEq R]
abbrev Counts (R : Type) := R → Count

def put (h : Counts R) (r : R) (n : Count) : Counts R :=
  fun i => if i = r then n else h i

inductive Exit (R : Type) where
  | invalid
  | abort (h : Counts R)
  | lastOwner
  | normal (h : Counts R)

/-- An arbitrary transformation summarizes the entire middle of this path,
including non-Host drop glue and changes to other strong counts. -/
def run (p : List Event) (h : Counts R) (r : R) (middle : Counts R → Counts R) : Exit R :=
  if ordered p then
    match inc (h r) with
    | .abort n => .abort (put h r n)
    | .ok n =>
      let h' := middle (put h r n)
      match dec (h' r) with
      | .ok m => .normal (put h' r m)
      | .lastOwner => .lastOwner
      | _ => .invalid
    | _ => .invalid
  else .invalid

theorem overflow (p : List Event) (hp : p ∈ paths) (h : Counts R) (r : R)
    (middle : Counts R → Counts R) (full : h r = limit) :
    run p h r middle = .abort (put h r 0) := by
  simp only [run, all_returns p hp, ite_true, full, boundaries.2.1]

theorem balance (p : List Event) (hp : p ∈ paths) (h : Counts R) (r : R)
    (middle : Counts R → Counts R) (live : h r ≠ 0) (room : h r ≠ limit)
    (owners : 2 ≤ middle (put h r (h r + 1)) r) :
    let during := put h r (h r + 1)
    let beforeDrop := middle during
    ∃ final, run p h r middle = .normal final ∧ final r ≠ 0 ∧
      (final r).toNat + (during r).toNat = (beforeDrop r).toNat + (h r).toNat ∧
      ∀ i, i ≠ r → during i = h i ∧ final i = beforeDrop i := by
  let m := middle (put h r (h r + 1))
  obtain ⟨hi, ha⟩ := clone_live (h r) live room
  obtain ⟨hd, hb, hn⟩ := release_live (m r) owners
  refine ⟨put m r (m r - 1), ?_, by simpa [put] using hn, ?_, ?_⟩
  · simp only [run, all_returns p hp, ite_true, hi]
    change (match dec (m r) with
      | .ok n => Exit.normal (put m r n)
      | .lastOwner => .lastOwner
      | _ => .invalid) = _
    rw [hd]
  · change (put m r (m r - 1) r).toNat + (put h r (h r + 1) r).toNat = (m r).toNat + _
    simp only [put, ite_true]
    omega
  · intro i ne
    simp [put, ne, m]

theorem neutral (p : List Event) (hp : p ∈ paths) (h : Counts R) (r : R)
    (live : h r ≠ 0) (room : h r ≠ limit) :
    run p h r id = .normal h := by
  obtain ⟨hi, ha⟩ := clone_live (h r) live room
  have liveNat : (h r).toNat ≠ 0 := fun e => live (BitVec.eq_of_toNat_eq e)
  have two : 2 ≤ h r + 1 := BitVec.le_def.mpr (show 2 ≤ (h r + 1).toNat by omega)
  have hd := (release_live _ two).1
  simp only [run, all_returns p hp, ite_true, hi, id, put, hd]
  congr 1
  funext i
  by_cases e : i = r <;> simp [put, e, BitVec.add_sub_cancel]

end HostHandles
#assert_module_standard_axioms
#emit_soroban_theorem_type HostHandles.all_returns
#emit_soroban_theorem_type HostHandles.boundaries
#emit_soroban_theorem_type HostHandles.clone_live
#emit_soroban_theorem_type HostHandles.release_live
#emit_soroban_theorem_type HostHandles.overflow
#emit_soroban_theorem_type HostHandles.balance
#emit_soroban_theorem_type HostHandles.neutral
