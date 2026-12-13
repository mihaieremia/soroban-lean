import SorobanLean.SDK.RecordAccounting

/-!
A synthetic settlement journal projected from committed requests. This proves
balance and return-value properties of that projection. Applying these laws
to an actual event stream requires a separate event decoding and emission proof.
-/
namespace SorobanLean.SDK.SettlementEvents

open SorobanLean.Host SorobanLean.SDK.RecordAccounting

abbrev Receipt := Request × Option Amount

structure Event where
  asset : RuntimeVal
  movement : Int
  balanceAfter : Int

def events (xs : List Receipt) : List Event :=
  xs.filterMap fun (r, outcome) =>
    outcome.map fun v => ⟨r.asset, delta r.change, v.val⟩

def net (asset : RuntimeVal) (es : List Event) : Int :=
  (es.map fun e => if e.asset = asset then e.movement else 0).sum

/-- Check each reported post-balance against the preceding external balance.
Only committed requests are present, including zero-change checkpoints. -/
def valid (held : RuntimeVal → Int) : List Event → Prop
  | [] => True
  | e :: tail =>
    e.balanceAfter = held e.asset + e.movement ∧
    valid (fun q => if q = e.asset then e.balanceAfter else held q) tail

theorem audit {assets s t xs} (trace : Trace assets s xs t)
    (initial : Reconciled assets s) :
    valid s.holdings (events xs) ∧
      ∀ q, t.holdings q = s.holdings q + net q (events xs) := by
  induction trace with
  | nil => simp [events, valid, net]
  | rollback _ _ ih => exact ih initial
  | @success s t u xs r v member call settlement rest ih =>
    obtain ⟨ok, returned⟩ := committed initial member call settlement
    obtain ⟨checked, totals⟩ := ih ok
    have next : (fun q => if q = r.asset then v.val else s.holdings q) = t.holdings := by
      funext q
      by_cases h : q = r.asset
      · simp [h, returned]
      · simp [h, settlement.2 q h]
    change valid s.holdings (⟨r.asset, delta r.change, v.val⟩ :: events xs) ∧ _
    constructor
    · exact ⟨returned.trans settlement.1, next.symm ▸ checked⟩
    · intro q
      change u.holdings q = s.holdings q + net q (⟨r.asset, delta r.change, v.val⟩ :: events xs)
      rw [totals]
      by_cases h : q = r.asset
      · simp [net, h, settlement.1, Int.add_assoc]
      · simp [net, Ne.symm h, settlement.2 q h]

def receipt (assets : List RuntimeVal) (s : World) (input : Request × Bool) : Receipt :=
  let r := input.1
  let next := settle s.tokens r
  (r, if input.2 = true ∧ r.asset ∈ assets ∧ 0 ≤ next.wallet r.asset ∧ 0 ≤ next.held r.asset
      then (update s.records r).map Prod.snd else none)

def journal (assets : List RuntimeVal) (s : World) : List (Request × Bool) → List Receipt
  | [] => []
  | x :: xs => receipt assets s x :: journal assets (applyRequest assets s x) xs

theorem trace_journal (assets : List RuntimeVal) (s : World) (inputs : List (Request × Bool)) :
    Trace assets s.view (journal assets s inputs) (inputs.foldl (applyRequest assets) s).view := by
  induction inputs generalizing s with
  | nil => exact .nil _
  | cons x xs ih =>
    rw [journal, List.foldl_cons]
    dsimp only [receipt, applyRequest]
    split
    · rename_i eligible
      cases h : update s.records x.1 with
      | none => exact .rollback _ (ih _)
      | some p =>
        obtain ⟨m, v⟩ := p
        exact Trace.success (t := (World.mk m (settle s.tokens x.1)).view) x.1 v eligible.2.1 h
          (settle_exact s.tokens x.1) (ih ⟨m, settle s.tokens x.1⟩)
    · exact .rollback _ (ih _)

theorem mixed_balances (assets : List RuntimeVal) (s : World) (inputs : List (Request × Bool))
    (ok : Reconciled assets s.view) :
    let t := inputs.foldl (applyRequest assets) s
    let es := events (journal assets s inputs)
    valid s.tokens.held es ∧ ∀ q,
      t.tokens.held q = s.tokens.held q + net q es ∧
      t.tokens.wallet q = s.tokens.wallet q - net q es := by
  obtain ⟨checked, held⟩ := audit (trace_journal assets s inputs) ok
  refine ⟨checked, fun q => ⟨held q, ?_⟩⟩
  have total := (mixed_history assets s ok inputs).2 q
  specialize held q
  dsimp only [World.view] at held
  omega

end SorobanLean.SDK.SettlementEvents

#assert_module_standard_axioms
