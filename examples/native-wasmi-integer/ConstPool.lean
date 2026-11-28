import Std

namespace NativeWasmi

abbrev ConstRef := Fin (2 ^ 32)

/-- A logical view of the pinned engine's deduplicated vector. Membership
and first index implement its inverse map on distinct words. -/
structure ConstPool where
  words : List (BitVec 64)
  unique : words.Nodup
  capacity : words.length ≤ 2 ^ 32

namespace ConstPool

def empty : ConstPool := ⟨[], List.nodup_nil, by decide⟩

def get (pool : ConstPool) (reference : ConstRef) : Option (BitVec 64) :=
  pool.words[reference.val]?

def Extends (before after : ConstPool) : Prop :=
  ∀ ⦃reference value⦄, before.get reference = some value → after.get reference = some value

theorem Extends.refl (pool : ConstPool) : pool.Extends pool := by
  intro _ _ valid
  exact valid

theorem Extends.trans {first second last : ConstPool}
    (earlier : first.Extends second) (later : second.Extends last) : first.Extends last := by
  intro _ _ valid
  exact later (earlier valid)

structure Allocation (before : ConstPool) (value : BitVec 64) where
  reference : ConstRef
  pool : ConstPool
  preserves : before.Extends pool
  resolves : pool.get reference = some value

private def hit (pool : ConstPool) (value : BitVec 64) (index : Nat)
    (found : pool.words.idxOf? value = some index) : Allocation pool value := by
  have lookup : pool.words[index]? = some value := by
    obtain ⟨inside, same, _⟩ := List.idxOf?_eq_some_iff.mp found
    exact List.getElem?_eq_some_iff.mpr ⟨inside, same⟩
  have inside : index < pool.words.length := by
    obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp lookup
    exact inside
  let reference : ConstRef := ⟨index, Nat.lt_of_lt_of_le inside pool.capacity⟩
  exact ⟨reference, pool, .refl pool, lookup⟩

private def append (pool : ConstPool) (value : BitVec 64)
    (missing : pool.words.idxOf? value = none) (fits : pool.words.length < 2 ^ 32) :
    Allocation pool value := by
  have absent := List.idxOf?_eq_none_iff.mp missing
  let next : ConstPool :=
    ⟨pool.words ++ [value], by
      refine List.nodup_append.mpr ⟨pool.unique, by simp, ?_⟩
      intro word present other member equal
      exact absent ((equal.trans (List.mem_singleton.mp member)) ▸ present),
      by
        simp only [List.length_append, List.length_singleton]
        exact fits⟩
  let reference : ConstRef := ⟨pool.words.length, fits⟩
  refine ⟨reference, next, ?_, ?_⟩
  · intro previous word lookup
    obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp lookup
    simpa [get, next, List.getElem?_append_left inside] using lookup
  · change (pool.words ++ [value])[pool.words.length]? = some value
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp

/-- The occupied entry retains its reference. The vacant entry converts
the vector length to u32 before appending anything. -/
def allocate (pool : ConstPool) (value : BitVec 64) : Option (Allocation pool value) :=
  match found : pool.words.idxOf? value with
  | some index => some (hit pool value index found)
  | none =>
    if fits : pool.words.length < 2 ^ 32 then some (append pool value found fits)
    else none

theorem allocate_hit {pool : ConstPool} {value : BitVec 64} {index : Nat}
    {allocation : Allocation pool value}
    (found : pool.words.idxOf? value = some index)
    (success : pool.allocate value = some allocation) :
    allocation.pool = pool ∧ allocation.reference.val = index := by
  unfold allocate at success
  split at success
  · rename_i idx seen
    have same := Option.some.inj (seen.symm.trans found)
    subst idx
    simp only [Option.some.injEq] at success
    subst allocation
    exact ⟨rfl, rfl⟩
  · rename_i absent
    rw [found] at absent
    contradiction

theorem allocate_miss {pool : ConstPool} {value : BitVec 64}
    {allocation : Allocation pool value}
    (missing : pool.words.idxOf? value = none) (fits : pool.words.length < 2 ^ 32)
    (success : pool.allocate value = some allocation) :
    allocation.pool.words = pool.words ++ [value] ∧ allocation.reference.val = pool.words.length := by
  unfold allocate at success
  split at success
  · rename_i idx seen
    rw [missing] at seen
    contradiction
  · simp only [dite_eq_left fits, Option.some.injEq] at success
    subst allocation
    exact ⟨rfl, rfl⟩

theorem allocate_full {pool : ConstPool} {value : BitVec 64}
    (missing : pool.words.idxOf? value = none) (full : pool.words.length = 2 ^ 32) :
    pool.allocate value = none := by
  unfold allocate
  split
  · rename_i idx seen
    rw [missing] at seen
    contradiction
  · simp [full]

theorem allocate_room (pool : ConstPool) (value : BitVec 64)
    (room : pool.words.length < 2 ^ 32) : ∃ allocation, pool.allocate value = some allocation := by
  unfold allocate
  split
  · exact ⟨_, rfl⟩
  · rw [dite_eq_left room]
    exact ⟨_, rfl⟩

end ConstPool

end NativeWasmi
