import CompareFlow
import SorobanLean.Host.MapModel

namespace SorobanUniversal.LedgerAccess.Compare
open SorobanLean.Host

def rank : Tag → Option Nat
  | .Account => some 0
  | .Trustline => some 1
  | .ContractData => some 6
  | .ContractCode => some 7
  | _ => none

def spec (a b : Tag) : Rule :=
  match rank a, rank b with
  | some i, some j =>
    if i ≠ j then .fixed (compare i j)
    else match a with
    | .Account => .payload [.account]
    | .Trustline => .payload [.trustline]
    | .ContractData => .payload [.contract, .key, .durability]
    | .ContractCode => .payload [.code]
    | _ => .invalid
  | _, _ => .invalid

theorem dispatch_correct (a b : Tag) : dispatch a b = spec a b := by
  cases a <;> cases b <;> rfl

variable {S : Type}

theorem unsupported (a b : Tag) (h : rank a = none ∨ rank b = none)
    (fields : FieldCmp S) (s : S) :
    probe a b fields s = (.error (HostError.ofStorageError .storageInternalError), s) := by
  unfold probe
  rw [dispatch_correct]
  rcases h with ha | hb
  · simp [spec, ha, HostError.ofStorageError]
  · cases h : rank a <;> simp [spec, h, hb, HostError.ofStorageError]

theorem contract_data (fields : FieldCmp S) (s : S) :
    probe .ContractData .ContractData fields s =
    let c := fields .contract s
    match c.1 with
    | .ok .eq =>
      let k := fields .key c.2
      match k.1 with
      | .ok .eq => fields .durability k.2
      | _ => k
    | _ => c := by
  simp only [probe, dispatch, compareParts]
  rcases hc : fields .contract s with ⟨e | (_ | _ | _), t⟩ <;> try rfl
  simp only
  rcases hk : fields .key t with ⟨e | (_ | _ | _), u⟩ <;> try rfl
  simp only
  rcases hd : fields .durability u with ⟨e | (_ | _ | _), v⟩ <;> rfl

/-- This covers the checked index additions, subtraction, division and
unwrap in the comparison loop on the pinned 64-bit target. -/
theorem midpoint_bounds (left right length : Nat)
    (positive : left < right) (inside : right ≤ length) (word : length < 2 ^ 64) :
    let mid := left + (right - left) / 2
    left ≤ mid ∧ mid < right ∧ mid < length ∧ mid + 1 < 2 ^ 64 ∧
    right - (mid + 1) < right - left ∧ mid - left < right - left := by
  dsimp only
  omega

def reference (test : Nat → S → StateResult S) (left size : Nat) (s : S) : SearchResult S :=
  if size = 0 then (.ok none, s) else
    let mid := left + size / 2
    match test mid s with
    | (.error e, t) => (.error e, t)
    | (.ok .eq, t) => (.ok (some mid), t)
    | (.ok .gt, t) => reference test left (size / 2) t
    | (.ok .lt, t) => reference test (mid + 1) (size - (size / 2 + 1)) t
termination_by size
decreasing_by all_goals omega

theorem loop_correct (test : Nat → S → StateResult S) (fuel left right : Nat)
    (s : S) (ordered : left ≤ right) (enough : right - left < fuel) :
    execute test fuel left right (right - left) s = reference test left (right - left) s := by
  induction fuel generalizing left right s with
  | zero => omega
  | succ fuel ih =>
    rw [execute, reference]
    by_cases h : left < right
    · have hsize : right - left ≠ 0 := by omega
      simp only [h, ite_true, hsize, ite_false]
      rcases htest : test (left + (right - left) / 2) s with ⟨e | (_ | _ | _), t⟩ <;>
        simp only [branch] <;> try rfl
      · rw [ih _ _ t (by omega) (by omega)]
        congr 1
        omega
      · rw [ih _ _ t (by omega) (by omega)]
        congr 1
        omega
    · have hsize : right - left = 0 := by omega
      simp [h, hsize, stopped]

def binary (length : Nat) (entries : Nat → Tag) (key : Tag)
    (fields : Nat → FieldCmp S) (s : S) : SearchResult S :=
  execute (fun i => probe (entries i) key (fields i)) (length + 1) 0 length length s

theorem binary_correct (length : Nat) (entries : Nat → Tag) (key : Tag)
    (fields : Nat → FieldCmp S) (s : S) :
    binary length entries key fields s =
    reference (fun i => probe (entries i) key (fields i)) 0 length s := by
  simpa [binary] using loop_correct (fun i => probe (entries i) key (fields i))
    (length + 1) 0 length s (by omega) (by omega)

theorem footprint_correct (length : BitVec 64) (entries : Nat → Tag) (key : Tag)
    (fields : Nat → FieldCmp S) (s : S) (pay : Nat → S → Except HostError Unit × S)
    (slot : Nat → Option Storage.Access) (request : Storage.Access) :
    checked (lookup (search (leading length) s pay (binary length.toNat entries key fields))
      pay (fun i => (slot i).map encode)) (encode request) =
    let billed := pay (25 * (64 - length.clz.toNat + 1)) s
    match billed.1 with
    | .error e => (.error e, billed.2)
    | .ok () =>
      let located := reference (fun i => probe (entries i) key (fields i)) 0 length.toNat billed.2
      match located.1 with
      | .error e => (.error e, located.2)
      | .ok none => (.error (HostError.ofStorageError .exceededLimit), located.2)
      | .ok (some index) =>
        let charged := pay 25 located.2
        match charged.1 with
        | .error e => (.error e, charged.2)
        | .ok () =>
          match slot index with
          | none => (.error (.hostError 4 7), charged.2)
          | some a =>
            (if request.permits (some a) then .ok ()
             else .error (HostError.ofStorageError .exceededLimit), charged.2) := by
  rw [full_lookup]
  simp only [binary_correct]
  rfl

def found : VectorModel.SearchResult → Option Nat
  | .found i => some i
  | .missing _ => none

/-- State effects need not be empty. Forgetting them is justified only
when every in-range comparison, including its error, agrees at that state. -/
theorem range_refines {α : Type} (values : Array α) (cmp : α → Except HostError Ordering)
    (test : Nat → S → StateResult S)
    (agreement : ∀ i (inRange : i < values.size) s, (test i s).1 = cmp values[i])
    (base size : Nat) (bound : base + size ≤ values.size) (s : S) :
    (reference test base size s).1 =
      (VectorModel.binarySearchRange cmp values base size bound).map found := by
  induction size using Nat.strongRecOn generalizing base s with
  | ind size ih =>
    rw [reference, VectorModel.binarySearchRange]
    by_cases h : size = 0
    · subst size
      rfl
    · have hpos : 0 < size := by omega
      have inRange : base + size / 2 < values.size := by omega
      simp only [h, hpos, dite_true, ite_false]
      rw [← agreement _ inRange s]
      rcases ht : test (base + size / 2) s with ⟨e | (_ | _ | _), t⟩
      · rfl
      · exact ih _ (by omega) _ (by omega) t
      · rfl
      · exact ih _ (by omega) _ (by omega) t

theorem binary_refines {K V : Type} (entries : MapModel.Entries K V)
    (cmp : MapModel.KeyCompare K HostError) (key : K) (tags : Nat → Tag) (wanted : Tag)
    (fields : Nat → FieldCmp S)
    (agreement : ∀ i (h : i < entries.toArray.size) s,
      (probe (tags i) wanted (fields i) s).1 = cmp entries.toArray[i].1 key) (s : S) :
    ((binary entries.length tags wanted fields s).1.mapError MapModel.Error.comparison) =
      (MapModel.find cmp entries key).map found := by
  rw [binary_correct, range_refines entries.toArray (fun e => cmp e.1 key) _ agreement _ _ (by simp)]
  unfold MapModel.find
  cases VectorModel.binarySearchRange (fun e => cmp e.1 key) entries.toArray 0 entries.length (by simp) <;> rfl

end SorobanUniversal.LedgerAccess.Compare
#assert_module_standard_axioms
#audit_local_soroban_theorem SorobanUniversal.LedgerAccess.Compare.dispatch_correct
#emit_soroban_theorem_type SorobanUniversal.LedgerAccess.Compare.dispatch_correct
#audit_local_soroban_theorem SorobanUniversal.LedgerAccess.Compare.unsupported
#emit_soroban_theorem_type SorobanUniversal.LedgerAccess.Compare.unsupported
#audit_local_soroban_theorem SorobanUniversal.LedgerAccess.Compare.contract_data
#emit_soroban_theorem_type SorobanUniversal.LedgerAccess.Compare.contract_data
#audit_local_soroban_theorem SorobanUniversal.LedgerAccess.Compare.midpoint_bounds
#emit_soroban_theorem_type SorobanUniversal.LedgerAccess.Compare.midpoint_bounds
#audit_local_soroban_theorem SorobanUniversal.LedgerAccess.Compare.loop_correct
#emit_soroban_theorem_type SorobanUniversal.LedgerAccess.Compare.loop_correct
#audit_local_soroban_theorem SorobanUniversal.LedgerAccess.Compare.binary_correct
#emit_soroban_theorem_type SorobanUniversal.LedgerAccess.Compare.binary_correct
#audit_local_soroban_theorem SorobanUniversal.LedgerAccess.Compare.footprint_correct
#emit_soroban_theorem_type SorobanUniversal.LedgerAccess.Compare.footprint_correct
#audit_local_soroban_theorem SorobanUniversal.LedgerAccess.Compare.range_refines
#emit_soroban_theorem_type SorobanUniversal.LedgerAccess.Compare.range_refines
#audit_local_soroban_theorem SorobanUniversal.LedgerAccess.Compare.binary_refines
#emit_soroban_theorem_type SorobanUniversal.LedgerAccess.Compare.binary_refines
