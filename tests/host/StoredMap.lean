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

theorem bounded : Bounded schema cell initialized (fun _ => none) 0 :=
  ⟨[], by
    apply ledgerGet_after_ledgerSet_same cell.ctx initial initialized cell.durability cell.codec outer cell.key []
    rfl, empty schema, Nat.le_refl _⟩

theorem writable : Writable cell := by rfl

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

example (k : UInt32) :
    ∃ s, commit schema cell initialized [put k 7, disable k] = some s ∧
      observe schema cell s k = some (some (7, false, ())) := by
  obtain ⟨s, ok, _⟩ := commit_available schema cell [put k 7, disable k] bounded writable (by simp)
  refine ⟨s, ok, ?_⟩
  rw [committed_readback schema cell ready ok, put, disable, repeated]
  rfl

example (es : List (Edit UInt32 Record)) (room : es.length < 2^32) :
    ∃ s, commit schema cell initialized es = some s ∧
      ∀ k, observe schema cell s k = some (es.foldl update (fun _ => none) k) := by
  obtain ⟨s, ok, _⟩ := commit_available schema cell es bounded writable (by omega)
  exact ⟨s, ok, committed_readback schema cell ready ok⟩

example (xs : List (List (Edit UInt32 Record))) :
    ∃ v, Stored schema cell (xs.foldl (execute schema cell) initialized) v := by
  obtain ⟨v,h,_⟩ := lift_policy schema cell (fun _ => True) (fun _ => True)
    (fun _ _ _ _ => trivial) ready trivial xs (by simp)
  exact ⟨v,h⟩

abbrev Answer := List (Option Record) × List (Option Record)
abbrev Endpoint := Call UInt32 Record Answer
abbrev NextCall := Action UInt32 Record Answer

def capture (es : List (Edit UInt32 Record)) : Endpoint :=
  ⟨[4], es, fun before after => some (before, after)⟩

def abortAfterWrite : Endpoint := ⟨[4], [put 4 99], fun _ _ => none⟩

def sequence : List NextCall :=
  [fun _ => capture [put 4 7, disable 4],
   fun prev => match prev with
     | some (_, [some (n, _, _)]) => capture [put 4 (n + 1)]
     | _ => capture [],
   fun _ => abortAfterWrite,
   fun prev => if prev.isNone then capture [erase 4] else capture []]

def run := chain schema cell initialized none sequence
def disabled : Option Record := some (7, false, ())
def live : Option Record := some (8, true, ())
def expected : List (Option Answer) :=
  [some ([none], [disabled]), some ([disabled], [live]), none, some ([live], [none])]

#guard run.2 == expected
#guard observe schema cell run.1 4 == some none
#guard (commit schema cell initialized abortAfterWrite.edits).isSome
#guard (invoke schema cell initialized abortAfterWrite).2.isNone
#guard observe schema cell (invoke schema cell initialized abortAfterWrite).1 4 == some none
#guard (replay (fun _ => none) none sequence [true, true, true, true]).map Prod.snd == some expected
#guard (replay (fun _ => none) none sequence [true, true, true]).isNone
#guard (replay (fun _ => none) none sequence [true, true, true, true, false]).isNone

example (xs : List NextCall) (fits : Fits (fun _ => none) none 0 xs) :
    ∃ final, replay (fun _ => none) none xs (List.replicate xs.length true) =
      some (final, (chain schema cell initialized none xs).2) := by
  obtain ⟨v, h, _⟩ := chain_available schema cell bounded writable none xs fits
  exact ⟨v, h⟩

example : Fits (fun _ => none) none 0 sequence := by
  simp [Fits, sequence, logical, capture, abortAfterWrite, update, put, disable]

def tick (old : Option Record) : Option Answer → Option Record
  | none => old
  | some (_, after) => after.head?.getD none

def reports (c : Endpoint) : Prop :=
  c.keys = [4] ∧ ∀ before after x, c.finish before after = some x → x.2 = after

/-- Reconstruct the ledger record from public results alone. This holds for
every length and any edits, including repeated keys, erasures and rejection. -/
example (xs : List NextCall) (ok : ∀ f ∈ xs, ∀ prev, reports (f prev)) :
    let out := chain schema cell initialized none xs
    observe schema cell out.1 4 = some (out.2.foldl tick none) := by
  have step : ∀ (v : View UInt32 Record) (d : Option Record) (c : Endpoint) (x : Answer),
      v 4 = d → reports c →
      c.finish (c.keys.map v) (c.keys.map (c.edits.foldl update v)) = some x →
      c.edits.foldl update v 4 = tick d (some x) := by
    intro v d c x _ allowed returned
    simp [tick, allowed.2 _ _ _ returned, allowed.1]
  obtain ⟨v, stored, last⟩ := chain_policy schema cell tick (fun v d => v 4 = d)
    reports (fun _ _ h => h) step ready (d := none) rfl none xs ok
  exact (readback schema cell stored 4).trans (congrArg some last)

end StoredMapTests
#assert_module_standard_axioms
