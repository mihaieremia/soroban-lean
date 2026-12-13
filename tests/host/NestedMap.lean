import SorobanLean.SDK.NestedMap

namespace NestedMapTests
open SorobanLean.Host SorobanLean.SDK.NestedMap

def decode : RuntimeVal → Except Unit (BitVec 32)
  | .u32 n => .ok n
  | _ => .error ()

def a : RuntimeVal := .u32 1
def b : RuntimeVal := .u32 2
def initial : CollectionAbi.Entries :=
  [(a, .map [(a, .u32 10), (b, .u32 20)]), (b, .map [(a, .u32 30)])]
def expected : CollectionAbi.Entries :=
  [(a, .map [(a, .u32 99), (b, .u32 20)]), (b, .map [(a, .u32 30)])]

#guard (set [] a b (.u32 4)).toOption == some [(a, .map [(b, .u32 4)])]
#guard (get decode [] a b).toOption == some none
#guard (set initial a a (.u32 99)).toOption == some expected
#guard (get decode expected a b).toOption == some (some 20)
#guard (get decode expected b a).toOption == some (some 30)
#guard match set [(a, .void)] a b (.u32 4) with
  | .error .conversionPanic => true
  | _ => false
#guard match get decode [(a, .map [(b, .void)])] a b with
  | .error .conversionPanic => true
  | _ => false

example {m t u : CollectionAbi.Entries} {i j q k : RuntimeVal} {n y : BitVec 32}
    (order : CollectionAbi.Ordered m) (rows : OrderedRows m)
    (first : set m i j (.u32 n) = .ok t) (last : set t q k (.u32 y) = .ok u) :
    get decode u i j = .ok (some (if (i,j) = (q,k) then y else n)) := by
  rw [get_after_set (set_ordered first) (set_ordered_rows order rows first) last
    (show decode (.u32 y) = .ok y from rfl),
    get_after_set_same first (show decode (.u32 n) = .ok n from rfl)]
  split <;> rfl

end NestedMapTests

#assert_module_standard_axioms
