import SorobanLean.SDK.StoredMap
import SorobanLean.SDK.StructCodec
import SorobanLean.Host.ScValEncode

namespace Registry
open SorobanLean.Host SorobanLean.Host.LedgerState
open SorobanLean.SDK.StoredMap SorobanLean.SDK.StorageCodecs

abbrev Record := UInt32 × Bool × Unit
def record := (StructFields.field "count" ValCodec.u32
  (.field "live" ValCodec.bool .empty)).codec (by decide)
def schema : Schema UInt32 Record := ⟨KeyCodec.u32, record⟩
def ctx : Context :=
  { storage := ⟨1, fun _ => some .readWrite, 115, 4195⟩, source := 4 }
def cell : Cell UInt32 := ⟨ctx, .persistent, KeyCodec.u32, 7⟩
def initial : State :=
  { store := fun _ => none
    auth := SourceAccountAuth.State.start 4 ⟨1, "start", []⟩ []
    contractTtl := fun _ => none
    events := #[] }

def edits (k n : UInt32) : List (Edit UInt32 Record) :=
  [⟨k, fun _ => some (n, true, ())⟩,
   ⟨k, fun old => old.map fun r => (r.1, false, ())⟩]

/-- Missing ledger data defaults to an empty SDK map, unlike a conversion error. -/
def save (s : State) (es : List (Edit UInt32 Record)) : Option State := do
  let old ← (load cell s).toOption
  let next ← (batch schema (old.getD []) es).toOption
  (ledgerSet ctx s .persistent KeyCodec.u32 outer 7 next).toOption

theorem read_after_edit (s t : State) (k n : UInt32)
    (inv : load cell s = .ok none ∨ ∃ v, Stored schema cell s v)
    (ok : save s (edits k n) = some t) :
    observe schema cell t k = some (some (n, false, ())) ∧
    ∃ v, Stored schema cell t v := by
  obtain ⟨old, v, before, valid⟩ : ∃ old v, load cell s = .ok old ∧
      Represents schema (old.getD []) v := by
    rcases inv with missing | ⟨v,m,h,rep⟩
    · exact ⟨none, fun _ => none, missing, empty schema⟩
    · exact ⟨some m,v,h,rep⟩
  cases result : batch schema (old.getD []) (edits k n) with
  | error err => simp [save, before, result, Except.toOption] at ok
  | ok m =>
    cases put : ledgerSet ctx s .persistent KeyCodec.u32 outer 7 m with
    | error err => simp [save, before, result, put, Except.toOption] at ok
    | ok next =>
      simp [save, before, result, put, Except.toOption] at ok
      subst next
      have stored : Stored schema cell t ((edits k n).foldl update v) :=
        ⟨m, ledgerGet_after_ledgerSet_same _ _ _ _ _ _ _ _ put,
          batch_sound schema _ valid result⟩
      refine ⟨?_, _, stored⟩
      rw [readback schema cell stored, edits, repeated]
      rfl

inductive Call where
  | edit (key count : UInt32)
  | read (key : UInt32)
  | reject (key count : UInt32)
  | erase (key : UInt32)

def wire (v : RuntimeVal) : List UInt8 := (ScValEncode.encode v).data.toList
abbrev Row := List UInt8 × List UInt8

def run (s : State) : Call → Option (State × Row)
  | .read k => do
    let r ← observe schema cell s k
    return (s, wire (r.elim .void record.encode), [])
  | .reject k n => do
    let _ ← save s (edits k n)
    return (s, [], [])
  | .edit k n => do
    let t ← save s (edits k n)
    let some m ← (load cell t).toOption | none
    let some r ← observe schema cell t k | none
    return (t, wire (record.encode r), wire (.map m))
  | .erase k => do
    let t ← save s [⟨k, fun _ => none⟩]
    let some m ← (load cell t).toOption | none
    return (t, wire .void, wire (.map m))

def trace (s : State) : List Call → Option (List Row)
  | [] => some []
  | c :: cs => do
    let (t,r) ← run s c
    return r :: (← trace t cs)

def calls : List Call := [.edit 4 7, .read 4, .edit 9 2, .reject 4 99,
  .read 4, .edit 4 4294967295, .read 9, .erase 9, .read 9, .read 4, .erase 4, .read 4]
end Registry
#assert_module_standard_axioms
