import SorobanLean.SDK.MapOperations

namespace MapOperationsTests
open SorobanLean.Host SorobanLean.SDK SorobanLean.SDK.StorageCodecs

def schema : StoredMap.Schema UInt32 UInt32 := ⟨KeyCodec.u32, ValCodec.u32⟩
def digits (n : Nat) (p : UInt32 × UInt32) := n * 10 + p.2.toNat
def pairs : List (UInt32 × UInt32) := [(2,9), (1,4), (2,7)]
def expected : CollectionAbi.Entries := [(.u32 1, .u32 4), (.u32 2, .u32 7)]

#guard (Map.fromTypedArray schema pairs).toOption == some expected
#guard Map.lastAssignment pairs 2 == some 7
#guard Map.lastAssignment pairs 3 == none
#guard (Map.foldEntries ValCodec.u32 ValCodec.u32 digits expected 0).toOption == some 47
#guard (Map.foldEntries ValCodec.u32 ValCodec.u32 digits [] 3).toOption == some 3

def malformed : CollectionAbi.Entries :=
  [(.u32 1, .void), (.u32 2, .u32 7), (.u32 3, .u32 8)]

-- A conversion error is yielded as one item. The next valid item remains accessible.
#guard match (show Map.Result Empty _ from do
    let it ← Map.try_iter malformed
    let (a,t) ← it.next ValCodec.u32.decode ValCodec.u32.decode
    let (b,u) ← t.next_back ValCodec.u32.decode ValCodec.u32.decode
    let (c,v) ← u.next ValCodec.u32.decode ValCodec.u32.decode
    let (d,_) ← v.next_back ValCodec.u32.decode ValCodec.u32.decode
    return (a, b, c, d, t.size_hint, v.len)) with
  | .ok (some (.error ()), some (.ok (3,8)), some (.ok (2,7)), none, (2, some 2), 0) => true
  | _ => false

-- The unwrapped iterator panics at the invalid value or key.
#guard match Map.foldEntries ValCodec.u32 ValCodec.u32 digits malformed 0 with
  | .error .conversionPanic => true
  | _ => false
#guard match Map.foldEntries ValCodec.u32 ValCodec.u32 digits [(.void,.u32 4)] 0 with
  | .error .conversionPanic => true
  | _ => false

example (m : CollectionAbi.Entries) (xs : OrderedMap ValCodec.u32 UInt32)
    (h : (ValCodec.sdkMap ValCodec.u32 ValCodec.u32).decode (.map m) = .ok xs) :
    Map.foldEntries ValCodec.u32 ValCodec.u32 (fun n p => n + p.2.toNat) m 0 =
      .ok (xs.val.foldl (fun n p => n + p.2.toNat) 0) :=
  Map.foldEntries_decoded _ _ _ _ h

-- For two successful assignments to the same entry, the intermediate
-- amount cancels. The aggregate is measured against the initial lookup.
example {m n t : CollectionAbi.Entries} {key a b : RuntimeVal} (p : RuntimeVal → Int)
    (first : Map.set StoredMap.cmp m key a = .ok n)
    (second : Map.set StoredMap.cmp n key b = .ok t) :
    ∃ old, Map.get StoredMap.cmp (Except.ok (ε := Unit)) m key = .ok old ∧
      Map.sumBy p t = Map.sumBy p m + (p b - (old.map p).getD 0) :=
  Map.sumBy_overwrite p first second

end MapOperationsTests
#assert_module_standard_axioms
