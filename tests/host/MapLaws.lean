import SorobanLean.ProofAudit
import SorobanLean.SDK.MapLaws

namespace MapLawTests
open SorobanLean.Host SorobanLean.SDK.Map

abbrev cmp := CollectionAbi.cmp (ε := Empty)
def decode : RuntimeVal → Except Unit (BitVec 32)
  | .u32 n => .ok n
  | _ => .error ()

def first : RuntimeVal := .vector [.bool true, .u32 1]
def last : RuntimeVal := .vector [.bool true, .u32 3]
def middle : RuntimeVal := .vector [.bool true, .u32 2]
def initial : CollectionAbi.Entries := [(first,.u32 10),(last,.u32 30)]
def edited : CollectionAbi.Entries := [(first,.u32 10),(middle,.u32 20),(last,.u32 30)]

#guard (set cmp initial middle (.u32 20)).toOption == some edited
#guard (set cmp edited middle (.u32 22)).toOption ==
  some [(first,.u32 10),(middle,.u32 22),(last,.u32 30)]
#guard (get cmp decode edited middle).toOption == some (some 20)
#guard (remove cmp edited middle).toOption == some (some (),initial)
#guard (remove cmp initial middle).toOption == some (none,initial)
#guard (contains_key cmp initial middle).toOption == some false
#guard match get cmp decode [(first,.void)] first with
  | .error .conversionPanic => true
  | _ => false

variable {xs ys zs : CollectionAbi.Entries} {k q : RuntimeVal} {n : BitVec 32} {r : Option Unit}

example (sorted : CollectionAbi.Ordered xs)
    (write : set cmp xs k (.u32 n) = .ok ys) (erase : remove cmp ys k = .ok (r,zs))
    (different : q ≠ k) :
    get cmp decode ys k = .ok (some n) ∧ contains_key cmp ys k = .ok true ∧
    get cmp decode zs k = .ok none ∧ contains_key cmp zs k = .ok false ∧
    get cmp decode zs q = get cmp decode xs q ∧
    contains_key cmp zs q = contains_key cmp xs q ∧ CollectionAbi.Ordered zs := by
  have laws := runtimeComparisonLaws
  have ordered := set_ordered laws write
  refine ⟨get_after_set_same laws write rfl, contains_after_set_same laws write,
    get_after_remove_same laws ordered erase, contains_after_remove_same laws ordered erase,
    ?_, ?_, remove_ordered laws ordered erase⟩
  · rw [get_after_remove_other laws ordered erase different, get_after_set_other laws sorted write different]
  · rw [contains_after_remove_other laws ordered erase different,
      contains_after_set_other laws sorted write different]

-- The unrelated read is preserved even if its decoder reports a conversion error.
example (sorted : CollectionAbi.Ordered xs)
    (write : set cmp xs k (.u32 n) = .ok ys) (different : q ≠ k)
    (before : get cmp decode xs q = .error .conversionPanic) :
    get cmp decode ys q = .error .conversionPanic := by
  rw [get_after_set_other runtimeComparisonLaws sorted write different, before]

end MapLawTests

#assert_module_standard_axioms
