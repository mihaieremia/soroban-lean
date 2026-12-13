import Sequence
import GetterProof
import BorrowProof

/-!
The body extraction abstracts the ledger accessor. Instantiate it with
the result projection of the separately checked borrow schedule. The state
effect is supplied by that schedule, not an extracted RefCell runtime.
-/
namespace SorobanUniversal.Sequence.Bridge
open SorobanLean.Host srbl_host30 soroban_env_host.ledger_info
open Aeneas Aeneas.Std
set_option linter.concreteInstances false

abbrev State (S : Type) := LedgerBorrow.Frame LedgerInfo S
abbrev Report (S H : Type) := LedgerBorrow.Callback LedgerInfo → State S → H × S

variable {S H E : Type}

def info (li : LedgerInfo) : LedgerContext.Info where
  protocolVersion := li.protocol_version.bv
  sequence := li.sequence_number.bv
  timestamp := li.timestamp.bv
  networkId := ⟨(li.network_id.val.map (fun x => UInt8.ofBitVec x.bv)).toArray, by
    rw [List.size_toArray, List.length_map, Array.property]
    simp⟩
  maxEntryTtl := li.max_entry_ttl.bv

def borrow (report : Report S H) (s : State S) : Except H Unit × State S :=
  if LedgerBorrow.available s.flag then (.ok (), s)
  else
    let busy := report (.error "Context" "InternalError" "host.0.ledger.try_borrow failed") s
    (.error busy.1, {s with rest := busy.2})

def missing (report : Report S H) (s : State S) : H × State S :=
  let err := report (.err "Context" "InternalError" "missing ledger info")
    {s with flag := s.flag + 1}
  (err.1, {s with rest := err.2})

def context (report : Report S H) (c : Context (State S) E H) : Context (State S) E H :=
  {c with ledger := fun s => s.ledger.map info, borrow := borrow report, internal := missing report}

def read (report : Report S H) (s : State S) : Except H LedgerInfo × State S :=
  LedgerBorrow.execute s id report

def phase (report : Report S H) : Step (State S) E (Except H Bits) := fun s =>
  let (r, next) := read report s
  (.ok (r.map (fun li => li.sequence_number.bv)), next)

/-- The model body uses the actual sequence field, with any diagnostic
state changes from the correct callback while the guard is held. -/
theorem phase_eq (report : Report S H) (c : Context (State S) E H) :
    phase report = (context report c).body := by
  funext s
  unfold phase read
  rw [LedgerBorrow.refinement]
  cases s with
  | mk flag ledger rest =>
    by_cases ok : LedgerBorrow.available flag <;> cases ledger <;>
      simp [context, Context.body, LedgerBorrow.run, borrow, missing, ok,
        LedgerContext.getLedgerSequence, info, Except.map]

theorem simulation (report : Report S H) (c : Context (State S) E H) :
    Sim id (phase report) ((context report c).phases.body ()) := by
  rw [phase_eq report c]
  exact fun _ => rfl

theorem restored (report : Report S H) :
    Preserves (fun s : State S => (s.flag, s.ledger)) (phase (E := E) report) := by
  intro s
  unfold phase read
  rw [LedgerBorrow.refinement]
  cases s with
  | mk flag ledger rest =>
    by_cases ok : LedgerBorrow.available flag <;> cases ledger <;> simp [ok]

variable {T : Type}

/-- Keep the complete ledger and borrow flags. Project only the rest of the
production state, which may change when the error callback runs. -/
def project (π : S → T) (s : State S) : State T := ⟨s.flag, s.ledger, π s.rest⟩

def ReportSim (π : S → T) (rp : Report S H) (rm : Report T H) : Prop :=
  ∀ action s, ((rp action s).1, π (rp action s).2) = rm action (project π s)

theorem read_commutes (π : S → T) (rp : Report S H) (rm : Report T H) (h : ReportSim π rp rm)
    (s : State S) :
    ((read rp s).1, project π (read rp s).2) = read rm (project π s) := by
  unfold read LedgerBorrow.execute
  cases s with
  | mk flag ledger rest =>
    simp only [project]
    generalize LedgerBorrow.production flag ledger = o
    cases o with
    | mk action during after =>
      have eq := h action ⟨during, ledger, rest⟩
      simp only [project] at eq
      cases action <;> first | rfl | simp [← eq]

theorem projected_simulation (π : S → T) (rp : Report S H) (rm : Report T H)
    (h : ReportSim π rp rm) (c : Context (State T) E H) :
    Sim (project π) (phase rp) ((context rm c).phases.body ()) := by
  change Sim (project π) (phase rp) (context rm c).body
  rw [← phase_eq rm c]
  intro s
  unfold phase
  rw [← read_commutes π rp rm h s]

def packed (r : Except H Bits) : core.result.Result U64 H :=
  match r with
  | .error e => .Err e
  | .ok n => .Ok ⟨Value.fromU32 n⟩

abbrev types (S H : Type) : GetterTypes := ⟨State S, H⟩

/-- Connect the extracted wrapper and closure to the model's body. This
retains the exact error value, caller and backward function. -/
theorem getter [C : CallerModel] (report : Report S H) (c : Context (State S) E H)
    (s : State S) (caller : Option C.value) :
    ∃ r : Except H Bits,
      (context report c).body s = (.ok r, (read report s).2) ∧
      @srbl_host30.getter C (types S H)
        (@HostGetter.access (types S H) (fun t => (read report t).1)) s caller =
        .ok (packed r, caller, fun next => next) := by
  rw [← phase_eq report c, @HostGetter.getter_correct (types S H) C (fun t => (read report t).1) s caller]
  unfold phase
  cases read report s with
  | mk r next =>
    cases r with
    | error e => exact ⟨.error e, rfl, rfl⟩
    | ok li => exact ⟨.ok li.sequence_number.bv, rfl, rfl⟩

/-- Projected form for attaching a production phase. A concrete diagnostic
simulation remains a named obligation, even for this one getter. -/
theorem getter_projected [C : CallerModel] (π : S → T) (rp : Report S H) (rm : Report T H)
    (h : ReportSim π rp rm) (c : Context (State T) E H) (s : State S)
    (caller : Option C.value) :
    ∃ r : Except H Bits,
      (context rm c).body (project π s) = (.ok r, project π (read rp s).2) ∧
      @srbl_host30.getter C (types S H)
        (@HostGetter.access (types S H) (fun t => (read rp t).1)) s caller =
        .ok (packed r, caller, fun next => next) := by
  have sim := projected_simulation π rp rm h c s
  change ((phase rp s : Except E (Except H Bits) × State S).1, project π (read rp s).2) =
    (context rm c).body (project π s) at sim
  rw [← sim, @HostGetter.getter_correct (types S H) C (fun t => (read rp t).1) s caller]
  unfold phase
  cases read rp s with
  | mk r next =>
    cases r with
    | error e => exact ⟨.error e, rfl, rfl⟩
    | ok li => exact ⟨.ok li.sequence_number.bv, rfl, rfl⟩

end SorobanUniversal.Sequence.Bridge
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Bridge.phase_eq
#emit_soroban_theorem_type SorobanUniversal.Sequence.Bridge.simulation
#emit_soroban_theorem_type SorobanUniversal.Sequence.Bridge.restored
#emit_soroban_theorem_type SorobanUniversal.Sequence.Bridge.getter
#emit_soroban_theorem_type SorobanUniversal.Sequence.Bridge.read_commutes
#emit_soroban_theorem_type SorobanUniversal.Sequence.Bridge.projected_simulation
#emit_soroban_theorem_type SorobanUniversal.Sequence.Bridge.getter_projected
