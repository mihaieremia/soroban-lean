import SorobanLean.Host.RuntimeVal
import SorobanLean.ProofAudit

namespace SorobanLean.Host.SparseScan
abbrev Fields := List (String × RuntimeVal)

/-- Decoded sparse branch of host 30.0.1 host/data_helper.rs map_unpack_impl.
Sorted valid symbol inputs, successful charging and comparisons in String order. -/
def scan : List String → Fields → List RuntimeVal
  | [], _ => []
  | _ :: qs, [] => .void :: scan qs []
  | q :: qs, (k,v) :: rest =>
    if k < q then scan (q :: qs) rest
    else if k = q then v :: scan qs rest
    else .void :: scan qs ((k,v) :: rest)
termination_by qs m => qs.length + m.length

def project (qs : List String) (m : Fields) : List RuntimeVal :=
  qs.map (fun q => (m.lookup q).getD .void)

theorem skip (qs : List String) (m : Fields) (k : String) (v : RuntimeVal)
    (lt : ∀ q ∈ qs, k < q) : project qs ((k,v)::m) = project qs m := by
  apply List.map_congr_left
  intro q hq
  have ne : q ≠ k := fun e => Std.lt_irrefl (e ▸ lt q hq)
  simp only [List.lookup, beq_eq_false_iff_ne.mpr ne]

theorem correct (qs : List String) (m : Fields)
    (order : qs.Pairwise (· < ·)) (sorted : m.Pairwise (fun a b => a.1 < b.1)) :
    scan qs m = project qs m := by
  match qs, m with
  | [], _ => rw [scan]; rfl
  | q :: qs, [] =>
    rw [scan, correct qs [] (List.pairwise_cons.mp order).2 sorted]
    rfl
  | q :: qs, (k,v) :: rest =>
    obtain ⟨afterQ, oq⟩ := List.pairwise_cons.mp order
    obtain ⟨afterK, ok⟩ := List.pairwise_cons.mp sorted
    rw [scan]
    rcases Std.lt_trichotomy k q with lt | eq | gt
    · rw [ite_eq_left lt, correct (q :: qs) rest order ok, skip (q :: qs) rest k v]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | mem
      · exact lt
      · exact Std.lt_trans lt (afterQ x mem)
    · subst k
      rw [ite_eq_right (Std.lt_irrefl), ite_eq_left rfl, correct qs rest oq ok]
      change _ = ((_ :: rest).lookup q).getD .void :: project qs ((q,v)::rest)
      rw [skip qs rest q v afterQ]
      simp [List.lookup]
    · have ne : k ≠ q := fun e => Std.lt_irrefl (e ▸ gt)
      rw [ite_eq_right (fun h => Std.lt_irrefl (Std.lt_trans gt h)), ite_eq_right ne, correct qs ((k,v)::rest) oq sorted]
      have miss : (((k,v)::rest).lookup q) = none := by
        apply List.lookup_eq_none_iff.mpr
        intro p hp
        apply bne_iff_ne.mpr
        rcases List.mem_cons.mp hp with rfl | mem
        · exact Ne.symm ne
        · have h : q < p.1 := Std.lt_trans gt (afterK p mem)
          intro e
          rw [e] at h
          exact Std.lt_irrefl h
      simp [project, miss]
termination_by qs.length + m.length

end SorobanLean.Host.SparseScan
#assert_module_standard_axioms
