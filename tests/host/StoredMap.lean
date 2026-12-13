import SorobanLean.SDK.StoredMap
import SorobanLean.SDK.StructCodec

namespace StoredMapTests
open SorobanLean.Host SorobanLean.Host.LedgerState
open SorobanLean.SDK.StoredMap SorobanLean.SDK.StorageCodecs

abbrev Record := UInt32 × Bool × Unit

def record := (StructFields.field "count" ValCodec.u32
  (.field "live" ValCodec.bool .empty)).codec (by decide)
def schema : Schema UInt32 Record := ⟨KeyCodec.u32, record⟩
def ctx : Context :=
  { storage := ⟨1, fun _ => some .readWrite, 119, 199⟩, source := 4 }
def cell : Cell UInt32 := ⟨ctx, .persistent, KeyCodec.u32, 7⟩
def initial : State :=
  { store := fun _ => none
    auth := SourceAccountAuth.State.start 4 ⟨1, "start", []⟩ []
    contractTtl := fun _ => none
    events := #[] }

def initialized := (ledgerSet ctx initial .persistent KeyCodec.u32 outer 7 []).toOption.getD initial

theorem ready : Stored schema cell initialized (fun _ => none) := by
  refine ⟨[], ?_, empty schema⟩
  apply ledgerGet_after_ledgerSet_same cell.ctx initial initialized cell.durability cell.codec outer cell.key []
  rfl

def put (k n : UInt32) : Edit UInt32 Record := ⟨k, fun _ => some (n, true, ())⟩
def disable (k : UInt32) : Edit UInt32 Record :=
  ⟨k, fun old => old.map fun r => (r.1, false, ())⟩
def erase (k : UInt32) : Edit UInt32 Record := ⟨k, fun _ => none⟩

def actions := [[put 4 7, put 9 2, disable 4], [erase 9], [put 9 3, disable 9]]
def final := actions.foldl (execute schema cell) initialized

#guard observe schema cell final 4 == some (some (7, false, ()))
#guard observe schema cell final 9 == some (some (3, false, ()))
#guard observe schema cell final 10 == some none
#guard observe schema cell (execute schema cell final [erase 9]) 9 == some none
#guard (commit schema cell initial [put 4 7]).isNone

example (k : UInt32) (s : State)
    (ok : commit schema cell initialized [put k 7, disable k] = some s) :
    observe schema cell s k = some (some (7, false, ())) := by
  rw [committed_readback schema cell ready ok, put, disable, repeated]
  rfl

example (xs : List (List (Edit UInt32 Record))) :
    ∃ v, Stored schema cell (xs.foldl (execute schema cell) initialized) v := by
  obtain ⟨v,h,_⟩ := lift_policy schema cell (fun _ => True) (fun _ => True)
    (fun _ _ _ _ => trivial) ready trivial xs (by simp)
  exact ⟨v,h⟩

end StoredMapTests
#assert_module_standard_axioms
