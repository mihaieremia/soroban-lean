import SorobanLean.ProofAudit
import SorobanLean.SDK.Vector
import SorobanLean.Host.CollectionAbi

/-!
Postconditions for the SDK's decoded vector operations. Each write returns a
new vector. Reads still run the caller's decoder, which may fail. Bounds on
length refer to the SDK's UInt32 length representation.
-/
namespace SorobanLean.SDK.Vector

open SorobanLean.Host

variable {xs ys : List α} {i j : UInt32} {x y : α}

/-- Relate a successful SDK set directly to the host put. -/
theorem set_ok_iff : set xs i x = .ok ys ↔ VectorModel.put xs i.toNat x = .ok ys := by
  change (VectorModel.put xs i.toNat x).mapError Error.host = .ok ys ↔ _
  cases VectorModel.put xs i.toNat x <;> simp [Except.mapError]

theorem set_inside (h : i.toNat < xs.length) :
    set xs i x = .ok (xs.set i.toNat x) :=
  set_ok_iff.mpr (by simp [VectorModel.put, h])

theorem set_outside (h : xs.length ≤ i.toNat) :
    set xs i x = .error (.host .indexBounds) := by
  unfold set
  rw [VectorModel.put_out_of_bounds _ _ _ h]
  rfl

theorem len_after_set (written : set xs i x = .ok ys) : len ys = len xs := by
  have same := (VectorModel.put_spec (set_ok_iff.mp written)).2.2
  simp only [len, VectorModel.len, same]

theorem try_get_after_set (decode : α → Except ε β) (fits : xs.length < 2^32)
    (written : set xs i x = .ok ys) (j : UInt32) :
    try_get decode ys j =
      if j = i then .ok ((decode x).map some) else try_get decode xs j := by
  have raw := set_ok_iff.mp written
  have fits' : ys.length < 2^32 := by rw [(VectorModel.put_spec raw).2.2]; exact fits
  rw [try_get_spec _ _ _ fits', try_get_spec _ _ _ fits, VectorModel.put_at raw]
  by_cases h : j = i <;> simp [UInt32.toNat_inj, h]

theorem get_after_set_same {decode : α → Except ε β} (fits : xs.length < 2^32)
    (written : set xs i x = .ok ys) (decoded : decode x = .ok value) :
    get decode ys i = .ok (some value) := by
  rw [get, try_get_after_set _ fits written, ite_eq_left rfl, decoded]
  rfl

theorem get_after_set_other (decode : α → Except ε β) (fits : xs.length < 2^32)
    (written : set xs i x = .ok ys) (distinct : j ≠ i) :
    get decode ys j = get decode xs j := by
  rw [get, try_get_after_set _ fits written, ite_eq_right distinct]
  rfl

theorem set_twice (written : set xs i x = .ok ys) (y : α) :
    set ys i y = set xs i y := by
  obtain ⟨bound, rfl, _⟩ := VectorModel.put_spec (set_ok_iff.mp written)
  rw [set_inside (by simpa using bound), set_inside bound, List.set_set]

theorem try_get_after_remove (decode : α → Except ε β) (fits : xs.length < 2^32)
    (removed : remove xs i = .ok (some (), ys)) (j : UInt32) :
    try_get decode ys j = .ok
      (match xs[if j.toNat < i.toNat then j.toNat else j.toNat + 1]? with
       | none => .ok none
       | some value => (decode value).map some) := by
  by_cases inside : i.toNat < xs.length
  · rw [remove_inside _ _ fits inside] at removed
    cases removed
    rw [try_get_spec _ _ _ (by rw [List.length_eraseIdx_of_lt inside]; omega),
      List.getElem?_eraseIdx]
    by_cases h : j.toNat < i.toNat <;> simp only [h, ↓reduceIte] <;> rfl
  · rw [remove_outside _ _ fits (Nat.le_of_not_lt inside)] at removed
    cases removed

theorem insert_inside (inside : i.toNat ≤ xs.length) (room : xs.length + 1 < 2^32) :
    insert xs i x = .ok (xs.take i.toNat ++ x :: xs.drop i.toNat) := by
  unfold insert
  rw [VectorModel.insert_spec, ite_eq_left ⟨inside, room⟩]
  rfl

theorem insert_spec (inserted : insert xs i x = .ok ys) :
    i.toNat ≤ xs.length ∧ ys = xs.take i.toNat ++ x :: xs.drop i.toNat ∧
    ys.length = xs.length + 1 ∧ ys.length < 2^32 := by
  unfold insert at inserted
  rw [VectorModel.insert_spec] at inserted
  split at inserted
  · rename_i h
    change Except.ok _ = _ at inserted
    cases inserted
    refine ⟨h.1, rfl, ?_⟩
    simp [Nat.min_eq_left h.1]
    omega
  · contradiction

theorem get_after_insert {decode : α → Except ε β} (inserted : insert xs i x = .ok ys)
    (decoded : decode x = .ok value) :
    get decode ys i = .ok (some value) := by
  obtain ⟨inside, rfl, _, fits⟩ := insert_spec inserted
  have length : (xs.take i.toNat).length = i.toNat := by simp [Nat.min_eq_left inside]
  rw [get, try_get_spec _ _ _ fits, List.getElem?_append_right (Nat.le_of_eq length),
    length, Nat.sub_self]
  simp [decoded, Except.map, Bind.bind, Except.bind, unwrapConversion]

theorem remove_after_insert (inserted : insert xs i x = .ok ys) :
    remove ys i = .ok (some (), xs) := by
  obtain ⟨inside, rfl, length, fits⟩ := insert_spec inserted
  rw [remove_inside _ i fits (by omega), List.eraseIdx_append]
  simp [Nat.min_eq_left inside]

theorem try_pop_front_after_push_front {decode : α → Except ε β}
    (pushed : push_front xs x = .ok ys) (decoded : decode x = .ok value) :
    try_pop_front decode ys = .ok (.ok (some value), xs) := by
  unfold push_front at pushed
  rw [VectorModel.push_front_spec] at pushed
  split at pushed
  · rename_i room
    change Except.ok _ = _ at pushed
    cases pushed
    exact try_pop_front_success _ _ _ _ room decoded
  · contradiction

theorem try_pop_back_after_push_back {decode : α → Except ε β}
    (pushed : push_back xs x = .ok ys) (decoded : decode x = .ok value) :
    try_pop_back decode ys = .ok (.ok (some value), xs) := by
  unfold push_back at pushed
  rw [VectorModel.push_back_spec] at pushed
  split at pushed
  · rename_i room
    change Except.ok _ = _ at pushed
    cases pushed
    exact try_pop_back_success _ _ _ _ (by simpa using room) decoded
  · contradiction

theorem get_after_append_left (decode : α → Except ε β) {zs : List α}
    (joined : append xs ys = .ok zs) (inside : i.toNat < xs.length) :
    get decode zs i = get decode xs i := by
  unfold append at joined
  rw [VectorModel.append_spec] at joined
  split at joined
  · rename_i room
    change Except.ok _ = _ at joined
    cases joined
    rw [get, get, try_get_spec _ _ _ (by simpa using room), try_get_spec _ _ _ (by omega),
      List.getElem?_append_left inside]
  · contradiction

theorem get_after_append_right (decode : α → Except ε β) {zs : List α}
    (joined : append xs ys = .ok zs) (offset : j.toNat = xs.length + i.toNat) :
    get decode zs j = get decode ys i := by
  unfold append at joined
  rw [VectorModel.append_spec] at joined
  split at joined
  · rename_i room
    change Except.ok _ = _ at joined
    cases joined
    rw [get, get, try_get_spec _ _ _ (by simpa using room), try_get_spec _ _ _ (by omega),
      List.getElem?_append_right (by omega), show j.toNat - xs.length = i.toNat by omega]
  · contradiction

theorem contains_spec {compare : α → α → Except ε Ordering} (fits : xs.length < 2^32)
    (law : ∀ a ∈ xs, ∃ o, compare x a = .ok o ∧ (o = .eq ↔ x = a)) :
    ∀ b, contains compare xs x = .ok b ↔ (b = true ↔ x ∈ xs) := by
  obtain ⟨index, raw, found⟩ := VectorModel.first_index_of_membership law
  intro b
  cases index with
  | none => rw [contains, first_index_of_none raw, ← found]; cases b <;> simp [Except.map]
  | some _ => rw [contains, first_index_of_some fits raw, ← found]; cases b <;> simp [Except.map]

theorem runtime_contains {values : List RuntimeVal} (needle : RuntimeVal) (b : Bool)
    (fits : values.length < 2^32) :
    contains (CollectionAbi.cmp (ε := Empty)) values needle = .ok b ↔
      (b = true ↔ needle ∈ values) :=
  contains_spec fits (fun a _ => ⟨_, rfl, ValueOrder.compareValues_eq_iff needle a⟩) b

theorem runtime_contains_after_set {values next : List RuntimeVal} {v : RuntimeVal}
    (fits : values.length < 2^32) (written : set values i v = .ok next) :
    contains (CollectionAbi.cmp (ε := Empty)) next v = .ok true := by
  have raw := set_ok_iff.mp written
  have fits' : next.length < 2^32 := by rw [(VectorModel.put_spec raw).2.2]; exact fits
  apply (runtime_contains v true fits').mpr
  exact iff_of_true rfl (List.mem_of_getElem? (by simpa using VectorModel.put_at raw i.toNat))

end SorobanLean.SDK.Vector
#assert_module_standard_axioms
