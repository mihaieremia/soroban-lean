import SorobanLean.Host.TransactionLaws

namespace TransactionLawsTests

open SorobanLean.Host LedgerState TransactionLaws Dispatch.Action

def ctx : Context :=
  { storage := ⟨7, fun _ => some .readWrite, 99, 222⟩
    source := 4 }

def initial : State :=
  { store := fun _ => none
    auth := SourceAccountAuth.State.start 4 ⟨7, "begin", []⟩ []
    contractTtl := fun _ => none
    events := #[] }

def record (k : RuntimeVal) := ctx.storage.slot .persistent k

def writeTwice (k k' : RuntimeVal) : Dispatch.Action Unit := do
  put ctx .persistent k (.u32 1)
  put ctx .persistent k' (.u32 2)

/-- The symbolic theorem can be specialized with either key relation. -/
theorem observed (i j : BitVec 32) :
    let k := RuntimeVal.u32 i
    let k' := RuntimeVal.u32 j
    let final := (runTx (writeTwice k k').toLedger initial).2
    Storage.valueAt final.store (record k) =
      if k = k' then some (.u32 2) else some (.u32 1) := by
  let k := RuntimeVal.u32 i
  let k' := RuntimeVal.u32 j
  let final := (runTx (writeTwice k k').toLedger initial).2
  have ok : runTx (writeTwice k k').toLedger initial = (.ok (), final) := by
    rfl
  change Storage.valueAt final.store _ = _
  unfold writeTwice at ok
  rw [two_puts ok]
  simp [record, Storage.Context.slot, k, k']

theorem same_key :
    let final := (runTx (writeTwice (.u32 3) (.u32 3)).toLedger initial).2
    Storage.valueAt final.store (record (.u32 3)) = some (.u32 2) := by
  simpa using observed 3 3

theorem other_key :
    let final := (runTx (writeTwice (.u32 3) (.u32 4)).toLedger initial).2
    Storage.valueAt final.store (record (.u32 3)) = some (.u32 1) := by
  simpa using observed 3 4

theorem untouched (s : State) (k k' : RuntimeVal) (q : Slot)
    (h : q ≠ record k) (h' : q ≠ record k') :
    (runTx (writeTwice k k').toLedger s).2.store q = s.store q := by
  apply Frames.run
  exact Frames.bind (Frames.put h) (fun _ => Frames.put h')

def changed : State :=
  let store := Storage.updateSlot initial.store (record (.u32 3)) (some ⟨.u32 7, some 222⟩)
  { initial with store, contractTtl := projectReferences store initial.contractTtl }

theorem immediate_read :
    runTx (do
      put ctx .persistent (.u32 3) (.u32 7)
      read ctx .persistent (.u32 3) : Dispatch.Action RuntimeVal).toLedger initial =
    (.ok (.u32 7), changed) :=
  put_read_commit rfl

def attempted : Dispatch.Action Unit := do
  put ctx .persistent (.u32 3) (.u32 7)
  publish ctx [] (.u32 7)
  fail (.contractError 8)

theorem after_failure :
    let result := runTx attempted.toLedger initial
    result.1 = .error (.contractError 8) ∧ Rollback initial result.2 ∧
    result.2.events.size = 1 ∧ result.2.store (record (.u32 3)) = none :=
  ⟨rfl, failure (a := attempted) (e := .contractError 8) rfl, rfl, rfl⟩

end TransactionLawsTests
#assert_module_standard_axioms
