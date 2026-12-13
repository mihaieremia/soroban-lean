import SorobanLean.SDK.NestedPreservation

namespace NestedPreservationTests
open SorobanLean.Host SorobanLean.SDK.StorageCodecs SorobanLean.SDK.NestedPreservation

abbrev Record := UInt32 × Bool

def codec := ValCodec.pair ValCodec.u32 ValCodec.bool
def schema : Schema UInt32 Bool Record := ⟨KeyCodec.u32, KeyCodec.bool, codec⟩

def add (key : UInt32 × Bool) (n : UInt32) : Edit UInt32 Bool Record :=
  ⟨key, fun before =>
    let r := before.getD (0, false)
    (r.1 + n, r.2)⟩

def start : CollectionAbi.Entries :=
  [(.u32 1, .map [(.bool true, codec.encode (4, true))])]

def edits := [add (1, true) 2, add (1, false) 5, add (2, true) 6, add (1, true) 7]

#guard match batch schema start edits with
  | .ok m =>
    (read schema m (1, true)).toOption == some (some (13, true)) &&
    (read schema m (1, false)).toOption == some (some (5, false)) &&
    (read schema m (2, true)).toOption == some (some (6, false)) &&
    (read schema m (2, false)).toOption == some none &&
    (read schema start (1, true)).toOption == some (some (4, true))
  | _ => false

#guard match batch schema [(.u32 2, .void)] edits with
  | .error .conversionPanic => true
  | _ => false

#guard match batch schema [(.u32 2, .map [(.bool true, .void)])] edits with
  | .error .conversionPanic => true
  | _ => false

example {m n : CollectionAbi.Entries} {view : View UInt32 Bool Record}
    (rep : Represents schema m view)
    (h : batch schema m edits = .ok n) (k : UInt32 × Bool) (r : Record)
    (old : view k = some r) :
    ∃ y, read schema n k = .ok (some y) ∧ y.2 = r.2 := by
  apply field_frame schema Prod.snd edits _ rep h old
  intro e he a
  simp only [edits, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> rfl

end NestedPreservationTests

#assert_module_standard_axioms
