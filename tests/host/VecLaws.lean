import SorobanLean.SDK.VecLaws

namespace VecLawTests

open SorobanLean.Host
open SorobanLean.SDK.Vector

def decodeBool : RuntimeVal → Except Unit Bool
  | .bool b => .ok b
  | _ => .error ()

-- Two successive writes. Read back the first slot using a symbolic second index.
theorem read_after_two_writes {xs ys zs : List RuntimeVal} {i j : UInt32} (fits : xs.length < 2^32)
    (firstWrite : set xs i (.bool true) = .ok ys)
    (secondWrite : set ys j (.bool false) = .ok zs) :
    get decodeBool zs i = .ok (some (decide (i ≠ j))) := by
  have fits' : ys.length < 2^32 := by
    rw [(VectorModel.put_spec (set_ok_iff.mp firstWrite)).2.2]
    exact fits
  by_cases same : i = j
  · subst j
    rw [get_after_set_same fits' secondWrite (show decodeBool (.bool false) = .ok false from rfl)]
    simp
  · rw [get_after_set_other _ fits' secondWrite same,
      get_after_set_same fits firstWrite (show decodeBool (.bool true) = .ok true from rfl)]
    simp [same]

theorem conversion_and_membership {xs ys : List RuntimeVal} {i : UInt32} (fits : xs.length < 2^32)
    (written : set xs i (.u32 7) = .ok ys) :
    try_get decodeBool ys i = .ok (.error ()) ∧
    contains (CollectionAbi.cmp (ε := Empty)) ys (.u32 7) = .ok true := by
  refine ⟨?_, runtime_contains_after_set fits written⟩
  rw [try_get_after_set _ fits written, ite_eq_left rfl]
  rfl

theorem set_at_end_fails : set [0, 1] 2 3 = .error (.host .indexBounds) := set_outside (by decide)
theorem insert_at_end_succeeds : insert [0, 1] 2 3 = .ok [0, 1, 3] :=
  insert_inside (xs := [0, 1]) (i := 2) (by decide) (by decide)

theorem inserted_value : get decodeBool [.u32 7, .bool true] 1 = .ok (some true) :=
  get_after_insert (xs := [.u32 7]) (x := .bool true) rfl rfl

theorem remove_recovers_original : remove [0, 3, 1] 1 = .ok (some (), [0, 1]) :=
  remove_after_insert (x := 3) rfl

theorem remove_shifts_next : try_get decodeBool [.bool true, .bool false] 1 = .ok (.ok (some false)) :=
  try_get_after_remove (α := RuntimeVal) (ys := [.bool true, .bool false]) (xs := [.bool true, .u32 7, .bool false]) (i := 1)
    decodeBool (by decide) rfl 1

theorem back_roundtrip : try_pop_back decodeBool [.u32 7, .bool true] = .ok (.ok (some true), [.u32 7]) :=
  try_pop_back_after_push_back (x := .bool true) rfl rfl

theorem front_roundtrip : try_pop_front decodeBool [.bool true, .u32 7] = .ok (.ok (some true), [.u32 7]) :=
  try_pop_front_after_push_front (x := .bool true) rfl rfl

theorem append_left : get decodeBool [.u32 7, .bool true] 0 = get decodeBool [.u32 7] 0 :=
  get_after_append_left (ys := [.bool true]) decodeBool rfl (by decide)

theorem append_right : get decodeBool [.u32 7, .bool true] 1 = get decodeBool [.bool true] 0 :=
  get_after_append_right (xs := [.u32 7]) decodeBool rfl rfl

theorem missing_runtime_value : contains (CollectionAbi.cmp (ε := Empty)) [.bool true, .bool false] (.u32 7)
    = .ok false := by
  rw [runtime_contains _ _ (by decide)]
  simp

end VecLawTests
#assert_module_standard_axioms
