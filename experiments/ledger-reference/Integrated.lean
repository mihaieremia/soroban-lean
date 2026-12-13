import Link
import Composition
import Conversion
open Aeneas Aeneas.Std srbl_abi srbl_host30.soroban_env_host.ledger_info
open SorobanLean.Host

namespace LedgerIntegration
open ChargeTrace

private theorem charged (p q : Pair) (xs : List Instruction) (trace : List Budget.Request)
    (matchesTrace : xs.map (request p) = trace)
    (successful : series p xs = .ok (.ok (), q)) :
    Budget.run (view p) trace = (.ok (), view q) := by
  obtain ⟨status, next, exec, eq⟩ := many p xs
  rw [successful, Result.ok.injEq] at exec
  cases exec
  rw [← matchesTrace]
  exact eq

private theorem unpack (b : BitVec 32) :
    unpack_u32 ⟨Value.fromU32 b⟩ = .ok (.Ok (Deadline.encode b)) := by
  rw [AbiCheck.unpacked_u, show U64.bv ⟨Value.fromU32 b⟩ = Value.fromU32 b by rfl,
    Value.tryU32_fromU32]
  rfl

/-- The caller supplies the trace selection and the ledger snapshot.
For successful extracted budget operations and extracted host deadline,
the two extracted ABI words drive the compiled guest. The decoded return
and both post-call budget states agree with the models. -/
theorem linked (info : LedgerInfo) (ctx : LedgerContext.Info)
    (sequence : ctx.sequence = info.sequence_number.bv)
    (ttl : ctx.maxEntryTtl = info.max_entry_ttl.bv)
    (rates : Meter.Schedule) (first second : UInt64) (p q r : Pair)
    (xs ys : List Instruction)
    (trace₁ : xs.map (request p) = (Meter.ledgerSequence ctx).trace rates first)
    (trace₂ : ys.map (request q) = (Meter.maxLiveUntil ctx).trace rates second)
    (budget₁ : series p xs = .ok (.ok (), q))
    (budget₂ : series q ys = .ok (.ok (), r))
    (bits : BitVec 32)
    (ok : info.max_live_until_ledger_checked = .ok (some (Deadline.encode bits))) :
    ((Meter.ledgerSequence ctx).invoke rates first (view p)).2 = view q ∧
    ∃ seqWord deadlineWord result : U64,
      pack_u32 info.sequence_number = .ok seqWord ∧
      pack_u32 (Deadline.encode bits) = .ok deadlineWord ∧
      LedgerImport.invoke ctx rates second (view q) = (.ok deadlineWord.bv, view r) ∧
      Remaining.remaining Remaining.guest seqWord.bv deadlineWord.bv = some result.bv ∧
      unpack_u32 result = .ok (.Ok (Deadline.encode (BitVec.ofNat 32 (info.max_entry_ttl.val - 1)))) := by
  have one := charged _ _ _ _ trace₁ budget₁
  have two := charged _ _ _ _ trace₂ budget₂
  have f₁ := (Meter.run_iff _ _ (by simp [Meter.Call.trace])).mp (congrArg Prod.fst one)
  have f₂ := (Meter.run_iff _ _ (by simp [Meter.Call.trace])).mp (congrArg Prod.fst two)
  have mid : ((Meter.ledgerSequence ctx).invoke rates first (view p)).2 = view q := by
    unfold Meter.Call.invoke
    rw [one]
  have deadline := (Deadline.import_success info ctx sequence ttl rates second (view q) bits).mpr ⟨f₂,ok⟩
  refine ⟨mid, ⟨Value.fromU32 info.sequence_number.bv⟩, ⟨Value.fromU32 bits⟩,
    ⟨Value.fromU32 (BitVec.ofNat 32 (info.max_entry_ttl.val - 1))⟩,
    AbiCheck.packed_u _, AbiCheck.packed_u (Deadline.encode bits), ?_, ?_, ?_⟩
  · exact Prod.ext deadline ((LedgerImport.budget_after _ _ _ _).trans (congrArg Prod.snd two))
  · have combined := LedgerLink.linked info ctx sequence ttl rates first second (view p) f₁
      (by rw [mid]; exact f₂) bits ok
    rw [sequence] at combined
    exact combined
  · exact unpack _

end LedgerIntegration
#assert_module_standard_axioms
#emit_soroban_theorem_type LedgerIntegration.linked
