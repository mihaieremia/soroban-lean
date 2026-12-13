import Integrated
import Rates
open Aeneas Aeneas.Std srbl_abi srbl_host30.soroban_env_host.ledger_info
open SorobanLean.Host ChargeTrace LedgerRates
namespace LedgerIntegration

/-- Both imports use the original extracted schedule. The dispatch order and
fuel are modeled, while the two price lists are derived from the cost tables. -/
theorem fromTables (info : LedgerInfo) (ctx : LedgerContext.Info)
    (sequence : ctx.sequence = info.sequence_number.bv)
    (ttl : ctx.maxEntryTtl = info.max_entry_ttl.bv)
    (first second : UInt64) (p q r : Pair)
    (budget₁ : series p (boundary first) = .ok (.ok (), q))
    (budget₂ : series q (boundary second) = .ok (.ok (), r))
    (bits : BitVec 32)
    (ok : info.max_live_until_ledger_checked = .ok (some (Deadline.encode bits))) :
    ((Meter.ledgerSequence ctx).invoke (rates p) first (view p)).2 = view q ∧
    ∃ seqWord deadlineWord result : U64,
      pack_u32 info.sequence_number = .ok seqWord ∧
      pack_u32 (Deadline.encode bits) = .ok deadlineWord ∧
      LedgerImport.invoke ctx (rates p) second (view q) = (.ok deadlineWord.bv, view r) ∧
      Remaining.remaining Remaining.guest seqWord.bv deadlineWord.bv = some result.bv ∧
      unpack_u32 result = .ok (.Ok (Deadline.encode (BitVec.ofNat 32 (info.max_entry_ttl.val - 1)))) := by
  apply linked info ctx sequence ttl (rates p) first second p q r
    (boundary first) (boundary second) _ _ budget₁ budget₂ bits ok
  · exact boundary_price p first
  · rw [boundary_price, stable p q _ _ budget₁]
    rfl

end LedgerIntegration
#assert_module_standard_axioms
#emit_soroban_theorem_type LedgerIntegration.fromTables
