import Outcome

namespace LedgerIntegration
open Aeneas Aeneas.Std srbl_abi srbl_host30.soroban_env_host.ledger_info
open SorobanLean.Host ChargeTrace LedgerRates

abbrev Answer := Except HostError (Option Value.Word)

/-- The compiled body is evaluated only if both imports delivered a value.
An unsupported instruction would yield a distinct ok-none result. -/
def guestRun (info : LedgerInfo) (first second : UInt64) (p : Pair) :
    Result (Answer × Pair) := do
  let (s, q) ← series p (boundary first)
  match s with
  | .error e => Result.ok (.error e, q)
  | .ok _ =>
    let seq ← pack_u32 info.sequence_number
    let (a, r) ← execute info second q
    Result.ok (a.map (Remaining.remaining Remaining.guest seq.bv), r)

/-- Independent decoded SDK specification. On either error, retain exactly
the budget observed at that boundary, without evaluating later calls. -/
def expected (ctx : LedgerContext.Info) (schedule : Meter.Schedule)
    (first second : UInt64) (initial : Budget.State) : Answer × Budget.State :=
  match (Meter.ledgerSequence ctx).invoke schedule first initial with
  | (.error e, q) => (.error e, q)
  | (.ok _, q) =>
    match LedgerImport.invoke ctx schedule second q with
    | (.error e, r) => (.error e, r)
    | (.ok _, r) =>
      match SorobanLean.SDK.Storage.max_ttl (some ctx) with
      | .error _ => (.ok none, r)
      | .ok n => (.ok (some (Value.fromU32 n.toBitVec)), r)

theorem guest_agrees (info : LedgerInfo) (ctx : LedgerContext.Info)
    (seq : ctx.sequence = info.sequence_number.bv)
    (ttl : ctx.maxEntryTtl = info.max_entry_ttl.bv)
    (first second : UInt64) (p : Pair) :
    ∃ answer r, guestRun info first second p = .ok (answer, r) ∧
      expected ctx (rates p) first second (view p) = (answer, view r) ∧
      answer ≠ .ok none ∧ rates r = rates p := by
  obtain ⟨s, q, ran, eq⟩ := many p (boundary first)
  rw [boundary_price] at eq
  have trace : Budget.run (view p) ((Meter.ledgerSequence ctx).trace (rates p) first) =
      (s, view q) := eq
  have fixed := stable p q _ _ ran
  have call : (Meter.ledgerSequence ctx).invoke (rates p) first (view p) =
      (s.map (fun _ => Except.ok ctx.sequence), view q) := by
    unfold Meter.Call.invoke
    rw [trace]
    rfl
  unfold guestRun expected
  rw [ran, bind_ok, call]
  cases s with
  | error e => exact ⟨.error e, q, rfl, rfl, by simp, fixed⟩
  | ok u =>
    cases u
    obtain ⟨a, r, exec, imp, same⟩ := outcome info ctx seq ttl second q
    rw [fixed] at imp
    have seqOk : ((Meter.ledgerSequence ctx).invoke (rates p) first (view p)).1 =
        .ok (.ok ctx.sequence) := by rw [call]; rfl
    change ∃ answer r, (Aeneas.Std.bind (pack_u32 info.sequence_number) fun seqWord =>
      Aeneas.Std.bind (execute info second q) fun response =>
      Result.ok (response.1.map (Remaining.remaining Remaining.guest seqWord.bv), response.2)) =
        .ok (answer, r) ∧ _
    rw [AbiCheck.packed_u, bind_ok, exec, bind_ok]
    simp only [Except.map, imp]
    cases a with
    | error e => exact ⟨.error e, r, rfl, rfl, by simp, same.trans fixed⟩
    | ok word =>
      have wordOk : (LedgerImport.invoke ctx (rates p) second
          ((Meter.ledgerSequence ctx).invoke (rates p) first (view p)).2).1 = .ok word := by
        rw [call]; exact congrArg Prod.fst imp
      obtain ⟨n, sdk, compiled, _⟩ := Remaining.sdk ctx (rates p) first second (view p) word seqOk wordOk
      rw [seq] at compiled
      simp only [sdk, show U64.bv ⟨Value.fromU32 info.sequence_number.bv⟩ = Value.fromU32 info.sequence_number.bv by rfl, compiled]
      exact ⟨.ok (some _), r, rfl, rfl, by simp, same.trans fixed⟩

end LedgerIntegration
#assert_module_standard_axioms
#emit_soroban_theorem_type LedgerIntegration.guest_agrees
