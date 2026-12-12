import Linked
import SorobanLean.SDK.Invocation

open Aeneas Aeneas.Std Result protocol
open SorobanLean.Host SorobanLean.Host.LedgerState SorobanLean.SDK.Invocation

namespace LinkedHost

def key : RuntimeVal := .symbol "TOTAL".toUTF8
def slot (ctx : Context) := ctx.storage.slot .instance key

/-- Missing instance data defaults to zero. A malformed stored value is outside the relation. -/
def total (ctx : Context) (store : Store) : Option U32 :=
  match Storage.getContractData ctx.storage store .instance key with
  | .error .missingValue => some 0#u32
  | .ok (.u32 bits) => some ⟨bits⟩
  | _ => none

theorem empty (ctx : Context) (id : Auth.ContractId) :
    initial = ok (0#u32, 0#u32) ∧
    total (ctx.forContract id) (fun _ => none) = some 0#u32 ∧
    total ctx (fun _ => none) = some 0#u32 := by
  exact ⟨Linked.initialization, rfl, rfl⟩

def write (ctx : Context) (s : State) (n : U32) : State :=
  let entry : Storage.Entry RuntimeVal := ⟨.u32 n.bv, Storage.ttlAt s.store (slot ctx)⟩
  { s with store := Storage.updateSlot s.store (slot ctx) (some entry) }

theorem write_spec (ctx : Context) (s : State) (n : U32) :
    Storage.putContractData ctx.storage s.store .instance key (.u32 n.bv) =
      .ok (write ctx s n).store := by
  rw [Storage.put_contract_data_spec]
  cases h : s.store (slot ctx) <;>
    simp [write, Storage.ttlAt, Storage.enforce, Storage.Context.ttlForNewEntry,
      Storage.Context.slot, slot] at h ⊢ <;> simp [h]

theorem read_write (ctx : Context) (s : State) (n : U32) :
    total ctx (write ctx s n).store = some n := by
  simp [total, Storage.getContractData, Storage.enforce, Storage.Context.slot, Storage.valueAt,
    write, slot, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem read_other (ctx other : Context) (s : State) (n : U32)
    (diff : slot other ≠ slot ctx) :
    total other (write ctx s n).store = total other s.store := by
  unfold total Storage.getContractData Storage.valueAt
  unfold slot at diff
  simp only [write, slot, Storage.update_slot_other _ _ _ _ diff]

def meter (delta : U32) (ctx : Context) : Action RuntimeVal := fun s =>
  match total ctx s.store with
  | none => (.error .unexpectedType, s)
  | some l =>
    match U32.checked_add l delta with
    | some n => (.ok (.u32 n.bv), write ctx s n)
    | _ => (.error .invalidValue, s)

def child (ctx : Context) (id : Auth.ContractId) (delta : U32) : Action RuntimeVal :=
  invoke ctx ⟨id, "add", [.u32 delta.bv]⟩ (meter delta)

def mirror (ctx : Context) (id : Auth.ContractId) (delta cap : U32) : Action U32 := fun s =>
  match (child ctx id delta).run s with
  | (.error e, next) => (.error e, next)
  | (.ok (.u32 bits), next) =>
    let n : U32 := ⟨bits⟩
    if n.val > cap.val then (.error (.contractError 1), next)
    else (.ok n, write ctx next n)
  | (_, next) => (.error .unexpectedType, next)

def pending (id : Auth.ContractId) (delta : U32) (ctx : Context) (s : State) (n : U32) :=
  popAuthFrame (write (ctx.forContract id) (pushAuthFrame ⟨id, "add", [.u32 delta.bv]⟩ s) n)

theorem child_ok (ctx : Context) (id : Auth.ContractId) (s : State) (delta l n : U32)
    (ready : checkReentry .prohibited s.activeFrames id = .ok ())
    (left : total (ctx.forContract id) s.store = some l) (sum : add l delta = ok (some n)) :
    (child ctx id delta).run s = (.ok (.u32 n.bv), pending id delta ctx s n) := by
  simp [add] at sum
  simp only [child, invoke, ExceptT.run, call, ready, meter, pending, pushAuthFrame, left, sum]

theorem commit (ctx : Context) (id : Auth.ContractId) (s : State) (delta cap l n : U32)
    (ready : checkReentry .prohibited s.activeFrames id = .ok ())
    (left : total (ctx.forContract id) s.store = some l) (sum : add l delta = ok (some n))
    (allowed : n.val ≤ cap.val) :
    runTx (mirror ctx id delta cap) s = (.ok n, write ctx (pending id delta ctx s n) n) := by
  have childStep := child_ok ctx id s delta l n ready left sum
  have step : (mirror ctx id delta cap).run s = (.ok n, write ctx (pending id delta ctx s n) n) := by
    change (mirror ctx id delta cap) s = _
    simp [mirror, childStep, Nat.not_lt.mpr allowed]
  simp only [runTx, step]

theorem late_rejection (ctx : Context) (id : Auth.ContractId) (s : State) (delta cap l r : U32)
    (distinct : ctx.contractId ≠ id)
    (ready : checkReentry .prohibited s.activeFrames id = .ok ())
    (left : total (ctx.forContract id) s.store = some l) (right : total ctx s.store = some r)
    (fits : l.val + delta.val ≤ U32.max) (over : cap.val < l.val + delta.val) :
    ∃ n staged,
      (child ctx id delta).run s = (.ok (.u32 n.bv), staged) ∧
      total (ctx.forContract id) staged.store = some n ∧ total ctx staged.store = some r ∧
      n.val = l.val + delta.val ∧ transaction l r delta cap = ok (none, l, r) ∧
      (runTx (mirror ctx id delta cap) s).1 = .error (.contractError 1) ∧
      Rollback s (runTx (mirror ctx id delta cap) s).2 := by
  obtain ⟨n, sum, _, tx, value⟩ := Linked.rollback l r delta cap fits over
  have childStep := child_ok ctx id s delta l n ready left sum
  refine ⟨n, pending id delta ctx s n, childStep, read_write (ctx.forContract id) s n,
    (read_other (ctx.forContract id) ctx s n
      (ctx.slot_separation id distinct .instance .instance key key)).trans right, value, tx, ?_⟩
  have step : (mirror ctx id delta cap).run s =
      (.error (.contractError 1), pending id delta ctx s n) := by
    change (mirror ctx id delta cap) s = _
    simp [mirror, childStep, value, over]
  simp only [runTx, step]
  exact ⟨True.intro, rollback_of_append s _ [] (by simp [pending, write, popAuthFrame, pushAuthFrame])⟩

theorem overflow (ctx : Context) (id : Auth.ContractId) (s : State) (delta cap l : U32)
    (ready : checkReentry .prohibited s.activeFrames id = .ok ())
    (left : total (ctx.forContract id) s.store = some l)
    (failed : add l delta = ok none) :
    (runTx (mirror ctx id delta cap) s).1 = .error .invalidValue ∧
    Rollback s (runTx (mirror ctx id delta cap) s).2 := by
  simp [add] at failed
  let pushed := pushAuthFrame ⟨id, "add", [.u32 delta.bv]⟩ s
  have step : (mirror ctx id delta cap).run s = (.error .invalidValue, rollbackChild s pushed) := by
    simp only [mirror, child, invoke, ExceptT.run, call, ready, meter, pushed, pushAuthFrame, left, failed]
  simp only [runTx, step]
  refine ⟨True.intro, rollback_of_append s _ [] ?_⟩
  have rollback := Events.Buffer.rollback_append s.events.toList []
  simp at rollback
  apply Array.toList_inj.mp
  simpa [rollbackChild, pushed, pushAuthFrame] using rollback

/-- Compare the extracted Rust result to two raw host slots, framing the rest of the store.
The Rust Option forgets why a call failed. The host retains its error and rollback metadata. -/
theorem correspondence (ctx : Context) (id : Auth.ContractId) (s : State) (delta cap l r : U32)
    (distinct : ctx.contractId ≠ id)
    (ready : checkReentry .prohibited s.activeFrames id = .ok ())
    (left : total (ctx.forContract id) s.store = some l) (right : total ctx s.store = some r) :
    let result := runTx (mirror ctx id delta cap) s
    ∃ l' r', transaction l r delta cap = ok (result.1.toOption, l', r') ∧
      total (ctx.forContract id) result.2.store = some l' ∧ total ctx result.2.store = some r' ∧
      (∀ k, k ≠ slot ctx → k ≠ slot (ctx.forContract id) → result.2.store k = s.store k) ∧
      (result.1.toOption = none → Rollback s result.2) := by
  dsimp only
  have failed (tx : transaction l r delta cap = ok (none, l, r))
      (err : HostError) (failure : (runTx (mirror ctx id delta cap) s).1 = .error err) :
      transaction l r delta cap = ok ((runTx (mirror ctx id delta cap) s).1.toOption, l, r) := by
    rw [failure]
    exact tx
  by_cases fits : l.val + delta.val ≤ U32.max
  · by_cases allowed : l.val + delta.val ≤ cap.val
    · obtain ⟨n, sum, _, tx, value⟩ := Linked.success l r delta cap fits allowed
      rw [commit ctx id s delta cap l n ready left sum (value ▸ allowed)]
      have sep := ctx.slot_separation id distinct .instance .instance key key
      refine ⟨n, n, tx, ?_, read_write ctx _ n, ?_, by intro h; cases h⟩
      · exact (read_other ctx (ctx.forContract id) (pending id delta ctx s n) n
          (Ne.symm sep)).trans (read_write (ctx.forContract id) s n)
      · intro k h k'
        change (write ctx (pending id delta ctx s n) n).store k = s.store k
        simp only [write, Storage.update_slot_other _ _ _ _ h, pending, popAuthFrame, pushAuthFrame,
          Storage.update_slot_other _ _ _ _ k']
    · obtain ⟨_, _, _, _, _, _, tx, failure, rollback⟩ :=
        late_rejection ctx id s delta cap l r distinct ready left right fits (Nat.lt_of_not_ge allowed)
      exact ⟨l, r, failed tx _ failure, rollback.store ▸ left, rollback.store ▸ right,
        fun k _ _ => congrFun rollback.store k, fun _ => rollback⟩
  · obtain ⟨failedAdd, tx⟩ := Linked.failure l r delta cap (Nat.lt_of_not_ge fits)
    obtain ⟨failure, rollback⟩ := overflow ctx id s delta cap l ready left failedAdd
    exact ⟨l, r, failed tx _ failure, rollback.store ▸ left, rollback.store ▸ right,
      fun k _ _ => congrFun rollback.store k, fun _ => rollback⟩

end LinkedHost
#assert_module_standard_axioms
