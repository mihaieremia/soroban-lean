import Actions

namespace LedgerOuter
open Aeneas Aeneas.Std srbl_host30.soroban_env_host.ledger_info
open SorobanLean.Host ChargeTrace LedgerRates LedgerIntegration LedgerActions

/-- Setup must succeed before the guest starts. After settlement, cleanup
may also run on an error. The caller supplies both traces, including which
charges are conditional on the guest answer. -/
def execute (info : LedgerInfo) (p : Pair) (setup : List Action)
    (after : Answer → List Action) : Result (Answer × Pair) := do
  let prep ← LedgerActions.series p setup
  match prep.1 with
  | .error e => Result.ok (.error e, prep.2)
  | .ok _ =>
    let guest ← metered info prep.2
    let final ← LedgerActions.series guest.2 (after guest.1)
    Result.ok (finish guest.1 final.1, final.2)

def model (ctx : LedgerContext.Info) (schedule : Meter.Schedule) (s : Budget.State)
    (setup : List Action) (after : Answer → List Action) : Answer × Budget.State :=
  match LedgerActions.run schedule s setup with
  | (.error e, q) => (.error e, q)
  | (.ok _, q) =>
    let (a, r) := modeled ctx schedule q
    let (status, t) := LedgerActions.run schedule r (after a)
    (finish a status, t)

theorem agrees (info : LedgerInfo) (ctx : LedgerContext.Info)
    (seq : ctx.sequence = info.sequence_number.bv)
    (ttl : ctx.maxEntryTtl = info.max_entry_ttl.bv) (p : Pair)
    (setup : List Action) (after : Answer → List Action) :
    ∃ answer t, execute info p setup after = .ok (answer, t) ∧
      model ctx (rates p) (view p) setup after = (answer, view t) ∧
      answer ≠ .ok none ∧ rates t = rates p := by
  obtain ⟨status, q, ran, spec, fixed⟩ := LedgerActions.sequence p setup
  unfold execute model
  rw [ran, bind_ok, spec]
  cases status with
  | error e => exact ⟨.error e, q, rfl, rfl, by simp, fixed⟩
  | ok u =>
    obtain ⟨a, r, invoked, decoded, valid, same⟩ := metered_agrees info ctx seq ttl q
    obtain ⟨out, t, charged, result, stable⟩ := LedgerActions.sequence r (after a)
    rw [fixed] at decoded
    rw [same, fixed] at result
    refine ⟨finish a out, t, ?_, ?_, ?_, stable.trans (same.trans fixed)⟩
    · change Aeneas.Std.bind (metered info q) (fun guest =>
        Aeneas.Std.bind (LedgerActions.series guest.2 (after guest.1)) (fun final =>
          Result.ok (finish guest.1 final.1, final.2))) = _
      rw [invoked, bind_ok, charged, bind_ok]
    · simp only [decoded, result]
    · cases out with
      | error => simp [finish]
      | ok => exact valid

/-- Installation precedes the lifetime of the refundable frame. After
installation a failed invocation setup must still release that memory. -/
def framed (info : LedgerInfo) (p : Pair) (install prepare : List Action)
    (release : UInt64) (post : Answer → List Action) : Result (Answer × Pair) := do
  let initial ← LedgerActions.series p install
  match initial.1 with
  | .error e => Result.ok (.error e, initial.2)
  | .ok _ =>
    let guest ← execute info initial.2 prepare (fun _ => [])
    let final ← LedgerActions.series guest.2 (.refund release :: post guest.1)
    Result.ok (finish guest.1 final.1, final.2)

def frameModel (ctx : LedgerContext.Info) (schedule : Meter.Schedule) (s : Budget.State)
    (install prepare : List Action) (release : UInt64) (post : Answer → List Action) :
    Answer × Budget.State :=
  match LedgerActions.run schedule s install with
  | (.error e, q) => (.error e, q)
  | (.ok _, q) =>
    let (a, r) := model ctx schedule q prepare (fun _ => [])
    let (status, t) := LedgerActions.run schedule r (.refund release :: post a)
    (finish a status, t)

theorem framed_agrees (info : LedgerInfo) (ctx : LedgerContext.Info)
    (seq : ctx.sequence = info.sequence_number.bv)
    (ttl : ctx.maxEntryTtl = info.max_entry_ttl.bv) (p : Pair)
    (install prepare : List Action) (release : UInt64) (post : Answer → List Action) :
    ∃ answer t, framed info p install prepare release post = .ok (answer, t) ∧
      frameModel ctx (rates p) (view p) install prepare release post = (answer, view t) ∧
      answer ≠ .ok none ∧ rates t = rates p := by
  obtain ⟨status, q, ran, spec, fixed⟩ := LedgerActions.sequence p install
  unfold framed frameModel
  rw [ran, bind_ok, spec]
  cases status with
  | error e => exact ⟨.error e, q, rfl, rfl, by simp, fixed⟩
  | ok u =>
    obtain ⟨a, r, invoked, decoded, valid, same⟩ := agrees info ctx seq ttl q prepare (fun _ => [])
    obtain ⟨out, t, charged, result, stable⟩ := LedgerActions.sequence r (.refund release :: post a)
    rw [fixed] at decoded
    rw [same, fixed] at result
    refine ⟨finish a out, t, ?_, ?_, ?_, stable.trans (same.trans fixed)⟩
    · change Aeneas.Std.bind (execute info q prepare (fun _ => [])) (fun guest =>
        Aeneas.Std.bind (LedgerActions.series guest.2 (.refund release :: post guest.1)) (fun final =>
          Result.ok (finish guest.1 final.1, final.2))) = _
      rw [invoked, bind_ok, charged, bind_ok]
    · simp only [decoded, result]
    · cases out with
      | error => simp [finish]
      | ok => exact valid

end LedgerOuter
#assert_module_standard_axioms
#emit_soroban_theorem_type LedgerOuter.agrees
#emit_soroban_theorem_type LedgerOuter.framed_agrees
