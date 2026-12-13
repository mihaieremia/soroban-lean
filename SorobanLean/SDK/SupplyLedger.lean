import SorobanLean.SDK.MapOperations
import SorobanLean.SDK.TypedStorageLaws

/-!
A decoded SDK model for conservation of a typed ledger total and a finite
map of records. A batch performs SDK lookups and mutations in order, then
writes the canonical map and the total in one transaction. Reading or staging
can fail before either write. A failed second write rolls back the first.

The projection uses signed mathematical quantities and checks that the
new total survives the supplied machine representation. It assumes a fixed
restored ledger context and codecs. No resource or production SDK refinement
is claimed. Changes are pure functions of the immediately preceding record.
-/
namespace SorobanLean.SDK.SupplyLedger

open SorobanLean.Host SorobanLean.Host.LedgerState
open StorageCodecs TypedStorage Invocation

structure Schema (κ α : Type) where
  key : ValCodec κ
  row : ValCodec α
  amount : α → Int

structure Edit (κ α : Type) where
  key : κ
  /-- Outer none rejects the batch. Inner none deletes the entry. -/
  change : Option α → Option (Option α)

variable {κ α : Type} (schema : Schema κ α)

abbrev Book := OrderedMap schema.key α

def rawAmount (raw : RuntimeVal) : Int :=
  match schema.row.decode raw with
  | .ok row => schema.amount row
  | .error _ => 0

theorem encodedAmount (row : α) : rawAmount schema (schema.row.encode row) = schema.amount row := by
  simp [rawAmount, schema.row.roundtrip]

def sum (xs : Book schema) : Int := Map.sumBy schema.amount xs.val

def entries (xs : Book schema) := OrderedMap.entries schema.key schema.row xs

theorem sum_raw (xs : Book schema) :
    Map.sumBy (rawAmount schema) (entries schema xs) = sum schema xs :=
  Map.sumBy_projection schema.key schema.row _ _ (encodedAmount schema)
    (OrderedMap.roundtrip schema.key schema.row xs)

theorem sum_iter (xs : Book schema) :
    Map.foldEntries schema.key schema.row (fun n p => n + schema.amount p.2)
      (entries schema xs) 0 = .ok (sum schema xs) :=
  Map.sumBy_decoded schema.key schema.row _ (OrderedMap.roundtrip schema.key schema.row xs)

def snapshot (xs : Book schema) (key : κ) :=
  Map.get StoredMap.cmp (Except.ok (ε := Unit)) (entries schema xs) (schema.key.encode key)

def write (xs : Book schema) (key : κ) (value : Option α) :=
  StoredMap.write ⟨schema.key.toKeyCodec, schema.row⟩ (entries schema xs) key value

def delta (previous : Option RuntimeVal) (value : Option α) :=
  (value.map schema.amount).getD 0 - (previous.map (rawAmount schema)).getD 0

theorem write_delta {xs ys : Book schema} {key : κ} {previous : Option RuntimeVal}
    {value : Option α} {raw : CollectionAbi.Entries}
    (read : snapshot schema xs key = .ok previous)
    (written : write schema xs key value = .ok raw)
    (decoded : (ValCodec.sdkMap schema.key schema.row).decode (.map raw) = .ok ys) :
    sum schema ys = sum schema xs + delta schema previous value := by
  have after : Map.sumBy (rawAmount schema) raw = sum schema ys :=
    Map.sumBy_projection schema.key schema.row _ _ (encodedAmount schema) decoded
  rw [← after, ← sum_raw]
  cases value with
  | some row =>
    change Map.set StoredMap.cmp (entries schema xs) (schema.key.encode key)
      (schema.row.encode row) = .ok raw at written
    obtain ⟨old, got, diff⟩ := Map.sumBy_set (rawAmount schema) written
    cases Except.ok.inj (read.symm.trans got)
    simpa [delta, encodedAmount] using diff
  | none =>
    change (Map.remove StoredMap.cmp (entries schema xs) (schema.key.encode key)).map Prod.snd = .ok raw at written
    cases removed : Map.remove StoredMap.cmp (entries schema xs) (schema.key.encode key) with
    | error err => rw [removed] at written; cases written
    | ok pair =>
      obtain ⟨flag, next⟩ := pair
      rw [removed] at written
      have eq : next = raw := Except.ok.inj written
      subst next
      obtain ⟨old, got, _, diff⟩ := Map.sumBy_remove (rawAmount schema) removed
      cases Except.ok.inj (read.symm.trans got)
      simp [delta, diff]; omega

def propose (e : Edit κ α) : Option RuntimeVal → Option (Option α)
  | none => e.change none
  | some raw => (schema.row.decode raw).toOption.bind (fun row => e.change (some row))

def stage (xs : Book schema) (e : Edit κ α) : Option (Book schema × Int) :=
  match snapshot schema xs e.key with
  | .error _ => none
  | .ok old =>
    match propose schema e old with
    | none => none
    | some value =>
      match write schema xs e.key value with
      | .error _ => none
      | .ok raw =>
        match (ValCodec.sdkMap schema.key schema.row).decode (.map raw) with
        | .error _ => none
        | .ok next => some (next, delta schema old value)

theorem stage_witness {xs ys : Book schema} {e : Edit κ α} {change : Int}
    (ok : stage schema xs e = some (ys, change)) :
    ∃ old replacement, snapshot schema xs e.key = .ok old ∧
      propose schema e old = some replacement ∧
      write schema xs e.key replacement = .ok (entries schema ys) ∧
      change = delta schema old replacement := by
  unfold stage at ok
  split at ok
  · contradiction
  · rename_i old read
    split at ok
    · contradiction
    · rename_i replacement chosen
      split at ok
      · contradiction
      · rename_i raw written
        split at ok
        · contradiction
        · rename_i next decoded
          cases ok
          exact ⟨_, _, read, chosen, written.trans (congrArg Except.ok
            (RuntimeVal.map.inj (OrderedMap.canonical schema.key schema.row decoded)).symm), rfl⟩

theorem stage_sum {xs ys : Book schema} {e : Edit κ α} {change : Int}
    (ok : stage schema xs e = some (ys, change)) :
    sum schema ys = sum schema xs + change := by
  obtain ⟨_, _, read, _, written, rfl⟩ := stage_witness schema ok
  exact write_delta schema read written (OrderedMap.roundtrip schema.key schema.row ys)

theorem stage_observation {xs ys : Book schema} {e : Edit κ α} {change : Int}
    (ok : stage schema xs e = some (ys, change)) :
    (∃ old replacement, snapshot schema xs e.key = .ok old ∧
      propose schema e old = some replacement ∧
      snapshot schema ys e.key = .ok (replacement.map schema.row.encode)) ∧
    ∀ q, q ≠ e.key → snapshot schema ys q = snapshot schema xs q := by
  obtain ⟨old, replacement, read, chosen, written, _⟩ := stage_witness schema ok
  have order := OrderedMap.ordered schema.key schema.row xs
  have ne (q : κ) (h : q ≠ e.key) : schema.key.encode q ≠ schema.key.encode e.key :=
    fun eq => h (schema.key.injective eq)
  cases replacement with
  | some row =>
    exact ⟨⟨old, some row, read, chosen, Map.get_after_set_same Map.runtimeComparisonLaws written rfl⟩,
      fun q h => Map.get_after_set_other Map.runtimeComparisonLaws order written (ne q h)⟩
  | none =>
    change (Map.remove StoredMap.cmp (entries schema xs) (schema.key.encode e.key)).map Prod.snd = _ at written
    cases h : Map.remove StoredMap.cmp (entries schema xs) (schema.key.encode e.key) with
    | error err => rw [h] at written; cases written
    | ok pair =>
      obtain ⟨flag, next⟩ := pair
      rw [h] at written
      have eq : next = entries schema ys := Except.ok.inj written
      subst next
      exact ⟨⟨old, none, read, chosen, Map.get_after_remove_same Map.runtimeComparisonLaws order h⟩,
        fun q diff => Map.get_after_remove_other Map.runtimeComparisonLaws order h (ne q diff)⟩

def batch (xs : Book schema) : List (Edit κ α) → Option (Book schema × Int)
  | [] => some (xs, 0)
  | e :: es =>
    match stage schema xs e with
    | none => none
    | some (mid, d) => (batch mid es).map (fun p => (p.1, d + p.2))

theorem batch_sum {xs ys : Book schema} {edits : List (Edit κ α)} {change : Int}
    (ok : batch schema xs edits = some (ys, change)) :
    sum schema ys = sum schema xs + change := by
  induction edits generalizing xs change with
  | nil => simp [batch] at ok; rw [ok.1, ← ok.2, Int.add_zero]
  | cons e es ih =>
    rw [batch] at ok
    cases first : stage schema xs e with
    | none => simp [first] at ok
    | some pair =>
      obtain ⟨mid, d⟩ := pair
      cases rest : batch schema mid es with
      | none => simp [first, rest] at ok
      | some restPair =>
        obtain ⟨last, tail⟩ := restPair
        simp only [first, rest, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ok
        obtain ⟨rfl, rfl⟩ := ok
        rw [ih rest, stage_sum schema first, Int.add_assoc]

theorem batch_frame {xs ys : Book schema} {edits : List (Edit κ α)} {change : Int}
    (ok : batch schema xs edits = some (ys, change)) (q : κ)
    (untouched : ∀ e ∈ edits, q ≠ e.key) : snapshot schema ys q = snapshot schema xs q := by
  induction edits generalizing xs change with
  | nil => simp [batch] at ok; rw [ok.1]
  | cons e es ih =>
    rw [batch] at ok
    cases first : stage schema xs e with
    | none => simp [first] at ok
    | some pair =>
      obtain ⟨mid, d⟩ := pair
      cases rest : batch schema mid es with
      | none => simp [first, rest] at ok
      | some restPair =>
        obtain ⟨last, tail⟩ := restPair
        simp only [first, rest, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ok
        obtain ⟨rfl, rfl⟩ := ok
        rw [ih rest (fun x hx => untouched x (List.mem_cons_of_mem _ hx))]
        exact (stage_observation schema first).2 q (untouched e (by simp))

/-- Independently observed totals must agree with the exact sum of the
deltas seen by successive SDK operations, even for repeated keys. -/
theorem conservation_iff {xs ys : Book schema} {edits : List (Edit κ α)} {change pre post : Int}
    (ok : batch schema xs edits = some (ys, change)) (initial : pre = sum schema xs) :
    post = sum schema ys ↔ post - pre = change := by
  rw [batch_sum schema ok, initial]
  omega

/-- One context and two distinct keys. Only actual representable totals may commit. -/
structure Layout (σ β : Type) where
  ctx : Context
  durability : Host.Storage.Durability
  keys : KeyCodec σ
  bookKey : σ
  supplyKey : σ
  separate : bookKey ≠ supplyKey
  totalCodec : ValCodec β
  quantity : β → Int
  represent : Int → β

variable {σ β : Type} (layout : Layout σ β)

def bookCell : Cell σ (Book schema) :=
  ⟨layout.ctx, layout.durability, layout.keys, ValCodec.sdkMap schema.key schema.row, layout.bookKey⟩

def totalCell : Cell σ β :=
  ⟨layout.ctx, layout.durability, layout.keys, layout.totalCodec, layout.supplyKey⟩

theorem distinct : (bookCell schema layout).slot ≠ (totalCell layout).slot := by
  intro same
  exact layout.separate (layout.keys.injective (congrArg Host.Storage.Slot.key same))

def Stored (s : State) (xs : Book schema) (n : β) : Prop :=
  (bookCell schema layout).read s = .ok (some xs) ∧ (totalCell layout).read s = .ok (some n)

def Conserved (s : State) : Prop :=
  ∃ xs n, Stored schema layout s xs n ∧ layout.quantity n = sum schema xs

def writeBoth (xs : Book schema) (n : β) : Action Unit := do
  (bookCell schema layout).set xs
  (totalCell layout).set n

def UnrelatedUnchanged (s t : State) : Prop :=
  ∀ {K V : Type} (other : Cell K V), other.slot ≠ (bookCell schema layout).slot →
    other.slot ≠ (totalCell layout).slot → other.read t = other.read s

variable {s t : State} {xs ys : Book schema} {n m : β}

theorem writeback (ok : runTx (writeBoth schema layout xs n) s = (.ok (), t)) :
    Stored schema layout t xs n ∧ UnrelatedUnchanged schema layout s t := by
  have ran : (writeBoth schema layout xs n).run s = (.ok (), t) := by
    unfold runTx at ok
    split at ok
    · cases ok; assumption
    · cases ok
  rw [writeBoth, Cell.bind_run] at ran
  cases h : ((bookCell schema layout).set xs).run s with
  | mk outcome mid =>
    rw [h] at ran
    cases outcome with
    | error err => cases ran
    | ok u =>
      cases u
      have h' : ((totalCell layout).set n).run mid = (.ok (), t) := ran
      exact ⟨⟨((totalCell layout).set_frame _ (distinct schema layout) h').trans
          ((bookCell schema layout).set_readback h),
        (totalCell layout).set_readback h'⟩,
        fun other ne1 ne2 => ((totalCell layout).set_frame other ne2 h').trans
          ((bookCell schema layout).set_frame other ne1 h)⟩

theorem stored_iff (stored : Stored schema layout s xs n) :
    Conserved schema layout s ↔ layout.quantity n = sum schema xs := by
  constructor
  · rintro ⟨rows, q, h, total⟩
    cases Option.some.inj (Except.ok.inj (stored.1.symm.trans h.1))
    cases Option.some.inj (Except.ok.inj (stored.2.symm.trans h.2))
    exact total
  · exact fun eq => ⟨_, _, stored, eq⟩

/-- This criterion works on two independently observed totals. The caller
does not need to use the reference adjustment in execute. -/
theorem committed_iff {edits : List (Edit κ α)} {change : Int}
    (stored : Stored schema layout s xs n) (initial : Conserved schema layout s)
    (staged : batch schema xs edits = some (ys, change))
    (ok : runTx (writeBoth schema layout ys m) s = (.ok (), t)) :
    Conserved schema layout t ↔ layout.quantity m - layout.quantity n = change :=
  (stored_iff schema layout (writeback schema layout ok).1).trans
    (conservation_iff schema staged ((stored_iff schema layout stored).mp initial))

/-- A successful writeback preserves all untouched record values when
the new map is reloaded from storage. This includes non-balance fields. -/
theorem committed_frame {edits : List (Edit κ α)} {change : Int}
    (stored : Stored schema layout s xs n)
    (staged : batch schema xs edits = some (ys, change))
    (ok : runTx (writeBoth schema layout ys m) s = (.ok (), t))
    (q : κ) (untouched : ∀ e ∈ edits, q ≠ e.key) :
    ((bookCell schema layout).read t).map (fun v => v.map (fun rows => snapshot schema rows q)) =
    ((bookCell schema layout).read s).map (fun v => v.map (fun rows => snapshot schema rows q)) := by
  rw [(writeback schema layout ok).1.1, stored.1]
  simp only [Except.map, Option.map_some, batch_frame schema staged q untouched]

theorem stored_frame (h : Stored schema layout s xs n) (same : t.store = s.store) :
    Stored schema layout t xs n ∧ UnrelatedUnchanged schema layout s t := by
  have frame {K V : Type} (c : Cell K V) : c.read t = c.read s :=
    ledgerGet_congr_slot _ _ _ _ _ _ _ (by rw [same])
  exact ⟨⟨(frame _).trans h.1, (frame _).trans h.2⟩, fun other _ _ => frame other⟩

inductive Outcome where
  | committed (change : Int)
  | rejected
  | overflow
  | unreadable
  | failed (e : HostError)

/-- Reference client. A failed stage or an unrepresentable new total is
rejected before writing. Errors during either write use ledger rollback. -/
def execute (s : State) (edits : List (Edit κ α)) : Outcome × State :=
  match (bookCell schema layout).read s, (totalCell layout).read s with
  | .ok (some rows), .ok (some supply) =>
    match batch schema rows edits with
    | none => (.rejected, s)
    | some (next, d) =>
      let proposed := layout.quantity supply + d
      let encoded := layout.represent proposed
      if layout.quantity encoded = proposed then
        match runTx (writeBoth schema layout next encoded) s with
        | (.ok (), after) => (.committed d, after)
        | (.error e, after) => (.failed e, after)
      else (.overflow, s)
  | _, _ => (.unreadable, s)

def attempt (s : State) (edits : List (Edit κ α)) := (execute schema layout s edits).2

def accounted : Outcome → Int
  | .committed d => d
  | _ => 0

theorem step (initial : Conserved schema layout s) (edits : List (Edit κ α)) :
    let last := attempt schema layout s edits
    Conserved schema layout last ∧ UnrelatedUnchanged schema layout s last ∧
    ∀ pre post, (totalCell layout).read s = .ok (some pre) →
      (totalCell layout).read last = .ok (some post) →
      layout.quantity post - layout.quantity pre = accounted (execute schema layout s edits).1 := by
  obtain ⟨rows, supply, h, eq⟩ := initial
  have same (after : State) (frame : after.store = s.store) :
      Conserved schema layout after ∧ UnrelatedUnchanged schema layout s after ∧
      ∀ pre post, (totalCell layout).read s = .ok (some pre) →
        (totalCell layout).read after = .ok (some post) →
        layout.quantity post - layout.quantity pre = 0 := by
    obtain ⟨kept, other⟩ := stored_frame schema layout h frame
    refine ⟨⟨_, _, kept, eq⟩, other, ?_⟩
    intro pre post p q
    cases Option.some.inj (Except.ok.inj (h.2.symm.trans p))
    cases Option.some.inj (Except.ok.inj (kept.2.symm.trans q))
    omega
  simp only [attempt, execute, h.1, h.2]
  simp only [h.2] at same
  cases staged : batch schema rows edits with
  | none => exact same s rfl
  | some pair =>
    obtain ⟨next, d⟩ := pair
    dsimp only
    split
    · rename_i fits
      cases run : runTx (writeBoth schema layout next (layout.represent (layout.quantity supply + d))) s with
      | mk outcome after =>
        cases outcome with
        | error e => exact same after (failed_storage run).1
        | ok u =>
          cases u
          obtain ⟨stored, frame⟩ := writeback schema layout run
          have preserved := (committed_iff schema layout h ⟨_, _, h, eq⟩ staged run).mpr (by omega)
          refine ⟨preserved, frame, ?_⟩
          intro pre post p q
          cases Option.some.inj (Except.ok.inj p)
          cases Option.some.inj (Except.ok.inj (stored.2.symm.trans q))
          change _ = d
          omega
    · exact same s rfl

def receipts (s : State) : List (List (Edit κ α)) → List Outcome
  | [] => []
  | edits :: later =>
    (execute schema layout s edits).1 :: receipts (attempt schema layout s edits) later

theorem receipts_length (s : State) (requests : List (List (Edit κ α))) :
    (receipts schema layout s requests).length = requests.length := by
  induction requests generalizing s with
  | nil => rfl
  | cons _ _ ih => simp only [receipts, List.length_cons, ih]

/-- Every committed prefix is reconciled. The change in the separately
stored supply equals the sum of committed record deltas; all remaining
receipts contribute zero. -/
theorem history (initial : Conserved schema layout s) (requests : List (List (Edit κ α))) :
    let last := requests.foldl (attempt schema layout) s
    Conserved schema layout last ∧ UnrelatedUnchanged schema layout s last ∧
    ∀ pre post, (totalCell layout).read s = .ok (some pre) →
      (totalCell layout).read last = .ok (some post) →
      layout.quantity post - layout.quantity pre =
        ((receipts schema layout s requests).map accounted).sum := by
  induction requests generalizing s with
  | nil =>
    refine ⟨initial, fun _ _ _ => rfl, ?_⟩
    intro pre post p q
    cases Option.some.inj (Except.ok.inj (p.symm.trans q))
    simp [receipts]
  | cons edits rest ih =>
    obtain ⟨mid, other, charged⟩ := step schema layout initial edits
    obtain ⟨last, tailOther, net⟩ := ih mid
    refine ⟨last, fun c n₁ n₂ => (tailOther c n₁ n₂).trans (other c n₁ n₂), ?_⟩
    intro pre post p q
    obtain ⟨_, current, stored, _⟩ := mid
    have first := charged pre current p stored.2
    have later := net current post stored.2 q
    rw [receipts, List.map_cons, List.sum_cons]
    omega

end SorobanLean.SDK.SupplyLedger
#assert_module_standard_axioms
