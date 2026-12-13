import SorobanLean.SDK.MapLaws
import SorobanLean.SDK.StorageCodecs

/-!
A decoded SDK position book and an independent projection of token holdings.
The token projection describes exact, fee-free settlement. The caller must
establish it for each committed external call. No host equivalence is assumed
by the map lemmas. The history covers registered keys, with no expiry.
-/
namespace SorobanLean.SDK.RecordAccounting

open SorobanLean.Host StorageCodecs

abbrev Amount := { v : Int // SacContractBalance.Fits v }
structure Position where
  amount : Amount
  epoch : UInt32

def codec : ValCodec Position :=
  (ValCodec.map2 "amount" "epoch" (by decide) ValCodec.i128Bounded ValCodec.u32).iso
    (fun p => ⟨p.1, p.2⟩) (fun p => (p.amount, p.epoch)) (fun _ => rfl)

abbrev lookup (m : CollectionAbi.Entries) (k : RuntimeVal) :=
  Map.get (CollectionAbi.cmp (ε := Empty)) codec.decode m k

abbrev store (m : CollectionAbi.Entries) (k : RuntimeVal) (p : Position) :=
  Map.set (CollectionAbi.cmp (ε := Empty)) m k (codec.encode p)

theorem read_written {m t k p} (h : store m k p = .ok t) :
    lookup t k = .ok (some p) :=
  Map.get_after_set_same Map.runtimeComparisonLaws h (codec.roundtrip p)

theorem frame {m t k p q} (order : CollectionAbi.Ordered m)
    (h : store m k p = .ok t) (diff : q ≠ k) : lookup t q = lookup m q :=
  Map.get_after_set_other Map.runtimeComparisonLaws order h diff

inductive Change where
  | deposit (units : Nat)
  | withdraw (units : Nat)
  | checkpoint (epoch : UInt32)

def delta : Change → Int
  | .deposit n => n
  | .withdraw n => -(n : Int)
  | .checkpoint _ => 0

def edit (p : Position) (c : Change) : Option Position :=
  let v := p.amount.val + delta c
  if h : 0 ≤ v ∧ SacContractBalance.Fits v then
    some ⟨⟨v, h.2⟩, match c with | .checkpoint e => e | _ => p.epoch⟩
  else none

theorem edit_fields {p c r} (h : edit p c = some r) :
    r.amount.val = p.amount.val + delta c ∧ 0 ≤ r.amount.val ∧
    r.epoch = (match c with | .checkpoint e => e | _ => p.epoch) := by
  dsimp only [edit] at h
  split at h
  · rename_i ok
    cases h
    exact ⟨rfl, ok.1, by cases c <;> rfl⟩
  · contradiction

structure Snapshot where
  records : CollectionAbi.Entries
  holdings : RuntimeVal → Int

def Reconciled (assets : List RuntimeVal) (s : Snapshot) : Prop :=
  CollectionAbi.Ordered s.records ∧ ∀ q ∈ assets, ∃ p,
    lookup s.records q = .ok (some p) ∧ p.amount.val = s.holdings q ∧ 0 ≤ s.holdings q

-- Independent token-side observations. They mention no stored records.
def Settled (before after : RuntimeVal → Int) (asset : RuntimeVal) (c : Change) : Prop :=
  after asset = before asset + delta c ∧ ∀ q, q ≠ asset → after q = before q

structure Request where
  asset : RuntimeVal
  change : Change

def update (m : CollectionAbi.Entries) (req : Request) : Option (CollectionAbi.Entries × Amount) := do
  let some old ← (lookup m req.asset).toOption | none
  let fresh ← edit old req.change
  let next ← (store m req.asset fresh).toOption
  return (next, fresh.amount)

theorem committed {assets s t req value}
    (initial : Reconciled assets s) (member : req.asset ∈ assets)
    (write : update s.records req = some (t.records, value))
    (transfer : Settled s.holdings t.holdings req.asset req.change) :
    Reconciled assets t ∧ value.val = t.holdings req.asset := by
  obtain ⟨p, read, prior, _⟩ := initial.2 req.asset member
  unfold update at write
  rw [read] at write
  cases h : edit p req.change with
  | none => simp [Except.toOption, h] at write
  | some r =>
    cases hs : store s.records req.asset r with
    | error err => simp [Except.toOption, h, hs] at write
    | ok m =>
      have pair : m = t.records ∧ r.amount = value := by
        simpa [Except.toOption, h, hs] using write
      rw [pair.1] at hs
      have changed := edit_fields h
      have eq : r.amount.val = t.holdings req.asset := by
        rw [changed.1, prior, transfer.1]
      refine ⟨⟨Map.set_ordered Map.runtimeComparisonLaws hs, ?_⟩, pair.2 ▸ eq⟩
      intro q hq
      by_cases same : q = req.asset
      · subst q
        exact ⟨r, read_written hs, eq, eq ▸ changed.2.1⟩
      · rw [frame initial.1 hs same, transfer.2 q same]
        exact initial.2 q hq

/-- Each observation includes an independently supplied token-side snapshot.
Failure restores both projections. Success may change only the requested asset. -/
inductive Trace (assets : List RuntimeVal) : Snapshot → List (Request × Option Amount) → Snapshot → Prop
  | nil (s) : Trace assets s [] s
  | rollback {s t xs} (r) : Trace assets s xs t → Trace assets s ((r, none) :: xs) t
  | success {s t u xs} (r : Request) (v : Amount)
      (member : r.asset ∈ assets)
      (call : update s.records r = some (t.records, v))
      (settlement : Settled s.holdings t.holdings r.asset r.change)
      (rest : Trace assets t xs u) : Trace assets s ((r, some v) :: xs) u

theorem history {assets s t xs} (trace : Trace assets s xs t)
    (initial : Reconciled assets s) : Reconciled assets t := by
  induction trace with
  | nil => exact initial
  | rollback _ _ ih => exact ih initial
  | success r v member call settlement rest ih =>
    exact ih (committed initial member call settlement).1

/-- Exact token accounting model. The observed contract holdings and the
owner's wallet are updated independently of the position map. -/
structure Tokens where
  held : RuntimeVal → Int
  wallet : RuntimeVal → Int

def settle (t : Tokens) (r : Request) : Tokens :=
  let change := delta r.change
  ⟨fun a => if a = r.asset then t.held a + change else t.held a,
   fun a => if a = r.asset then t.wallet a - change else t.wallet a⟩

theorem settle_exact (t : Tokens) (r : Request) :
    Settled t.held (settle t r).held r.asset r.change := by
  constructor
  · simp [settle]
  · intro q h
    simp [settle, h]

theorem settle_total (t : Tokens) (r : Request) (q : RuntimeVal) :
    (settle t r).held q + (settle t r).wallet q = t.held q + t.wallet q := by
  by_cases h : q = r.asset <;> simp [settle, h] <;> omega

structure World where
  records : CollectionAbi.Entries
  tokens : Tokens

def World.view (s : World) : Snapshot := ⟨s.records, s.tokens.held⟩

/-- Only attempt a registered asset with sufficient token funding.
The acceptance flag models permission and any enclosing frame rejection. -/
def applyRequest (assets : List RuntimeVal) (s : World) (input : Request × Bool) : World :=
  let r := input.1
  let next := settle s.tokens r
  if input.2 = true ∧ r.asset ∈ assets ∧ 0 ≤ next.wallet r.asset ∧ 0 ≤ next.held r.asset then
    match update s.records r with
    | some (records, _) => ⟨records, next⟩
    | none => s
  else s

def Sound (assets : List RuntimeVal) (initial : Tokens) (s : World) : Prop :=
  Reconciled assets s.view ∧ ∀ q,
    s.tokens.held q + s.tokens.wallet q = initial.held q + initial.wallet q

theorem apply_sound {assets initial s} (ok : Sound assets initial s) (input : Request × Bool) :
    Sound assets initial (applyRequest assets s input) := by
  dsimp only [applyRequest]
  split
  · rename_i eligible
    split
    · rename_i m value h
      exact ⟨(committed (t := ⟨m, (settle s.tokens input.1).held⟩) ok.1 eligible.2.1 h
        (settle_exact s.tokens input.1)).1,
        fun q => (settle_total s.tokens input.1 q).trans (ok.2 q)⟩
    · exact ok
  · exact ok

theorem mixed_history (assets : List RuntimeVal) (s : World)
    (ok : Reconciled assets s.view) (inputs : List (Request × Bool)) :
    Sound assets s.tokens (inputs.foldl (applyRequest assets) s) := by
  have preserve : ∀ (seq : List (Request × Bool)) (t : World), Sound assets s.tokens t →
      Sound assets s.tokens (seq.foldl (applyRequest assets) t) := by
    intro seq
    induction seq with
    | nil => exact fun _ h => h
    | cons x xs ih => exact fun _ h => ih _ (apply_sound h x)
  exact preserve inputs s ⟨ok, fun _ => rfl⟩

end SorobanLean.SDK.RecordAccounting

#assert_module_standard_axioms
