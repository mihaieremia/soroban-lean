import SorobanLean.SDK.TypedStorage

/-! Composition for heterogeneous writes in a single transaction on the decoded
ledger. Only disjoint slots preserve both readbacks. The second write observes
the intermediate ledger, including any newly created deadline. -/
namespace SorobanLean.SDK.TypedStorage
open SorobanLean.Host SorobanLean.Host.LedgerState SorobanLean.SDK.Invocation

variable {K V L W M U : Type} (a : Cell K V) (x : V) (b : Cell L W) (y : W)
    {s m t : State} {e : HostError}

def writePair : Action Unit := do
  a.set x
  b.set y

theorem pair_run (s : State) :
    (writePair a x b y).run s =
      match (a.set x).run s with
      | (.error err, failed) => (.error err, failed)
      | (.ok (), next) => (b.set y).run next := by
  simp only [writePair, ExceptT.run_bind]
  simp only [bind, StateT.bind]
  cases h : (a.set x).run s with
  | mk r st => cases r <;> rfl

theorem pair_commit (first : a.put x s = .ok m) (second : b.put y m = .ok t) :
    runTx (writePair a x b y) s = (.ok (), t) ∧ b.read t = .ok (some y) ∧
    (a.slot ≠ b.slot → a.read t = .ok (some x)) ∧
    ∀ c : Cell M U, c.slot ≠ a.slot → c.slot ≠ b.slot → c.read t = c.read s := by
  have ha := a.set_success.mpr first
  have hb := b.set_success.mpr second
  refine ⟨?_, b.set_readback hb, fun ne => ?_, fun c na nb => ?_⟩
  · simp only [runTx, pair_run, ha, hb]
  · exact (b.set_frame a ne hb).trans (a.set_readback ha)
  · exact (b.set_frame c nb hb).trans (a.set_frame c na ha)

theorem pair_first_failure (first : a.put x s = .error e) :
    runTx (writePair a x b y) s = (.error e, rollbackChild s s) := by
  have ha := a.set_failure.mpr ⟨first, rfl⟩
  simp only [runTx, pair_run, ha]

theorem pair_second_failure (first : a.put x s = .ok m) (second : b.put y m = .error e) :
    runTx (writePair a x b y) s = (.error e, rollbackChild s m) ∧
    (rollbackChild s m).store = s.store ∧ (rollbackChild s m).contractTtl = s.contractTtl := by
  have ha := a.set_success.mpr first
  have hb := b.set_failure.mpr ⟨second, rfl⟩
  refine ⟨?_, rfl, rfl⟩
  simp only [runTx, pair_run, ha, hb]

end SorobanLean.SDK.TypedStorage
