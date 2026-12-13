import SorobanLean.SDK.OrderedWrites

/-! Readback from the observable transaction outcome. A failed transaction
restores every cell read in the same context. A successful two-write action
exposes the last write unconditionally and the first on disjoint slots. -/
namespace SorobanLean.SDK.TypedStorage
open SorobanLean.Host SorobanLean.Host.LedgerState
open SorobanLean.SDK.StorageCodecs SorobanLean.SDK.Invocation

variable {K V L W α : Type} {s t : State}

theorem read_after_failure (c : Cell K V) {action : Action α} {e : HostError}
    (h : runTx action s = (.error e, t)) : c.read t = c.read s :=
  ledgerGet_congr_slot c.ctx t s c.d c.kc c.vc c.key (congrFun (failed_storage h).1 _)

theorem read_after_pair (a : Cell K V) (x : V) (b : Cell L W) (y : W)
    (h : runTx (writePair a x b y) s = (.ok (), t)) :
    b.read t = .ok (some y) ∧ (a.slot ≠ b.slot → a.read t = .ok (some x)) := by
  unfold runTx at h
  rw [pair_run] at h
  cases first : (a.set x).run s with
  | mk r m =>
    rw [first] at h
    cases r with
    | error => cases h
    | ok u =>
      cases u
      simp only at h
      cases second : (b.set y).run m with
      | mk q n =>
        rw [second] at h
        cases q with
        | error => cases h
        | ok v =>
          cases v
          cases h
          exact ⟨b.set_readback second, fun ne =>
            (b.set_frame a ne second).trans (a.set_readback first)⟩

end SorobanLean.SDK.TypedStorage
#assert_module_standard_axioms
