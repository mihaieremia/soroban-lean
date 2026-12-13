import Linked

namespace SorobanUniversal.Sequence.Represented
open Aeneas Aeneas.Std srbl_host30 ProductionFlow Metered LiveSchedule CallerFuel
open soroban_env_host.budget soroban_wasmi.store soroban_wasmi.func.caller
open BudgetWriteback

/-- Distinct address spaces for the live Rc<HostImpl> and Rc<RefCell<BudgetImpl>>. -/
structure HostRef where
  address : Nat
  deriving DecidableEq

structure BudgetRef where
  address : Nat
  deriving DecidableEq

structure HostImpl (S : Type) where
  ledger : Option srbl_Body.soroban_env_host.ledger_info.LedgerInfo
  flag : BitVec 64
  budget : BudgetRef
  rest : S

/-- The Heap functions name payloads by allocation. Aliasing is represented
by equal addresses, not by comparing payloads. Counters and liveness are
separate from the two payload heaps. -/
structure Machine (S : Type) where
  caller : Caller HostRef
  hosts : HostRef → HostImpl S
  budgets : Heap
  hostStrong : HostRef → BitVec 64
  budgetStrong : BudgetRef → BitVec 64

variable {S : Type}

def root (s : Machine S) := s.caller.ctx.store.data
def host (s : Machine S) := s.hosts (root s)
def ptr (s : Machine S) := (host s).budget.address

def Live (s : Machine S) : Prop :=
  s.hostStrong (root s) ≠ 0 ∧ s.budgetStrong (host s).budget ≠ 0

def project (s : Machine S) : World S :=
  ⟨(host s).flag, (host s).ledger,
    ⟨⟨s.budgets, ptr s, counter s.caller, if on s.caller then none else some (1, 6)⟩,
      (host s).rest⟩⟩

/-- The extracted fuel path uses the pointed-to Budget as Caller payload.
The type-parameterized uninspected Store fields retain their bitstreams. -/
def fuelCaller (s : Machine S) (phase : Phase) : C :=
  let c := s.caller
  let st := c.ctx.store
  let b := (load s.budgets (ptr s) (counter c) (project s).rest.1.disabled phase).budget
  ⟨⟨⟨st.inner, st.trampolines, b, st.limiter⟩⟩, c.«instance»⟩

theorem caller_inputs (s : Machine S) (phase : Phase) :
    let c := fuelCaller s phase
    let r := (project s).rest.1
    r.fuel = counter c ∧ r.disabled = disabled c (1, 6) ∧
    c.ctx.store.data = (load r.heap r.ptr r.fuel r.disabled phase).budget := ⟨rfl, rfl, rfl⟩

def replaceHost (s : Machine S) (next : HostImpl S) : Machine S :=
  {s with hosts := fun p => if p = root s then next else s.hosts p}

/-- Write the projected state through the existing root. The immutable
Budget Rc and engine metering configuration cannot be supplied by a hook. -/
def restore (s : Machine S) (w : World S) : Machine S :=
  let next := {host s with ledger := w.ledger, flag := w.flag, rest := w.rest.2}
  {replaceHost s next with budgets := w.rest.1.heap, caller := put s.caller w.rest.1.fuel}

def Compatible (s : Machine S) (w : World S) : Prop :=
  w.rest.1.ptr = ptr s ∧ w.rest.1.disabled = (project s).rest.1.disabled

theorem read_after_restore (s : Machine S) (w : World S) (same : Compatible s w) :
    project (restore s w) = w := by
  obtain ⟨hp, hd⟩ := same
  cases w with
  | mk flag ledger pair =>
    rcases pair with ⟨⟨heap, p, fuel, disabled⟩, rest⟩
    change p = ptr s at hp
    change disabled = (project s).rest.1.disabled at hd
    subst p
    subst disabled
    simp [project, restore, replaceHost, host, root, ptr, counter, on, put]
    rfl

theorem restore_read (s : Machine S) : restore s (project s) = s := by
  have he : (fun p => if p = root s then host s else s.hosts p) = s.hosts := by
    funext p
    split
    · subst p; rfl
    · rfl
  change {s with hosts := (fun p => if p = root s then host s else s.hosts p)} = s
  rw [he]

theorem restore_frame (s : Machine S) (w : World S) :
    root (restore s w) = root s ∧ ptr (restore s w) = ptr s ∧
    (Live (restore s w) ↔ Live s) ∧
    (∀ p, p ≠ root s → (restore s w).hosts p = s.hosts p) ∧
    (restore s w).caller = put s.caller w.rest.1.fuel := by
  simp [root, ptr, host, restore, replaceHost, Live, put]
  intro p h
  simp [h]

def commit (s : Machine S) (out : Output) : Machine S :=
  {s with caller := put s.caller out.2.1, budgets := setValue s.budgets (ptr s) out.2.2}

theorem projected_commit (s : Machine S) (out : Output) :
    project (commit s out) = LiveSchedule.post (project s) out := rfl

theorem commit_frame (s : Machine S) (out : Output) :
    let t := commit s out
    root t = root s ∧ t.hosts = s.hosts ∧ ptr t = ptr s ∧
    (Live t ↔ Live s) ∧ t.hostStrong = s.hostStrong ∧ t.budgetStrong = s.budgetStrong ∧
    (∀ p, (t.budgets p).flag = (s.budgets p).flag) ∧
    (∀ p, (t.budgets p).value = if p = ptr s then out.2.2 else (s.budgets p).value) ∧
    (∀ r, (t.hosts r).budget = (host s).budget →
      (t.budgets (t.hosts r).budget.address).value = out.2.2) := by
  refine ⟨rfl, rfl, rfl, Iff.rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro p
    by_cases h : p = ptr s <;> simp [commit, setValue, h]
  · intro p
    by_cases h : p = ptr s <;> simp [commit, setValue, h]
  · intro r h
    rw [h]
    simp [commit, setValue, ptr]

abbrev Conversion (S E : Type) := Phase → Xdr → Machine S → E × Machine S

def measure (x : Conversion S E) (p : Phase) : Step (Machine S) E Unit := fun s =>
  let r := (project s).rest.1
  let out := outcome (load s.budgets (ptr s) r.fuel r.disabled p) p
  let next := commit s out
  match out.1 with
  | .Ok _ => (.ok (), next)
  | .Err e =>
    let (fault, t) := x p e next
    (.error fault, t)

theorem meter_sim {E : Type} (x : Conversion S E) (y : Convert S E)
    (diag : ∀ phase e s, ((x phase e s).1, project (x phase e s).2) = y phase e (project s))
    (p : Phase) : Sim project (measure x p) (Metered.step (access y) p) := by
  intro s
  let r := (project s).rest.1
  let out := outcome (load s.budgets (ptr s) r.fuel r.disabled p) p
  change _ = (access y).commit p out (project s)
  unfold measure
  dsimp only [access]
  change ((match out.1 with
    | .Ok _ => (Except.ok (), commit s out)
    | .Err e => (Except.error (x p e (commit s out)).1, (x p e (commit s out)).2)).1, _) = _
  cases e : out.1 with
  | Ok _ => rfl
  | Err err =>
    dsimp only
    rw [← projected_commit, ← diag]

open soroban_env_host.vm.fuel_refillable
local instance : StoreProjection := DisabledMeter.projection
set_option linter.concreteInstances false

/-- All three phase operations see the engine and budget at the same live
root. Even on error there is a concrete retains-charges state before
the separate conversion callback. -/
theorem extracted {E : Type} (src : FuelRefillable C) (base : Methods)
    (x : Conversion S E) (s : Machine S) (p : Phase) :
    let c := fuelCaller s p
    let r := (project s).rest.1
    let out := outcome (load s.budgets (ptr s) r.fuel r.disabled p) p
    let next := commit s out
    Runtime.execute src c c.ctx.store.data p = .ok (out.1, put c out.2.1) ∧
    mutate s.budgets (ptr s) r.fuel r.disabled p = .ok next.budgets ∧
    next.caller = put s.caller out.2.1 ∧
    (Live next ↔ Live s) ∧
    measure x p s =
      match out.1 with
      | .Ok _ => (.ok (), next)
      | .Err e =>
        let (fault, t) := x p e next
        (.error fault, t) := by
  let c := fuelCaller s p
  have h := Runtime.dispatch src base c (1, 6) (fun _ => DisabledMeter.projected)
    s.budgets (ptr s) p
  exact ⟨h.1, h.2, rfl, Iff.rfl, rfl⟩

end SorobanUniversal.Sequence.Represented
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Represented.caller_inputs
#emit_soroban_theorem_type SorobanUniversal.Sequence.Represented.read_after_restore
#emit_soroban_theorem_type SorobanUniversal.Sequence.Represented.restore_read
#emit_soroban_theorem_type SorobanUniversal.Sequence.Represented.restore_frame
#emit_soroban_theorem_type SorobanUniversal.Sequence.Represented.projected_commit
#emit_soroban_theorem_type SorobanUniversal.Sequence.Represented.commit_frame
#emit_soroban_theorem_type SorobanUniversal.Sequence.Represented.meter_sim
#emit_soroban_theorem_type SorobanUniversal.Sequence.Represented.extracted
