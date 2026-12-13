import Deadline
import Remaining

namespace LedgerLink
open SorobanLean.Host srbl_host30.soroban_env_host.ledger_info

/-- Connect the extracted Rust deadline to the compiled guest and SDK model.
The two ordinary host calls share a ledger snapshot. Each fuel argument is
the consumption since the previous refill. Dispatch and setup are assumed. -/
theorem linked (info : LedgerInfo) (ctx : LedgerContext.Info)
    (sequence : ctx.sequence = info.sequence_number.bv)
    (ttl : ctx.maxEntryTtl = info.max_entry_ttl.bv)
    (rates : Meter.Schedule) (first second : UInt64) (s : Budget.State)
    (charged₁ : Meter.Fits s ((Meter.ledgerSequence ctx).trace rates first))
    (charged₂ : Meter.Fits ((Meter.ledgerSequence ctx).invoke rates first s).2
      ((Meter.maxLiveUntil ctx).trace rates second))
    (bits : BitVec 32)
    (ok : info.max_live_until_ledger_checked = .ok (some (Deadline.encode bits))) :
    Remaining.remaining Remaining.guest (Value.fromU32 ctx.sequence) (Value.fromU32 bits) =
      some (Value.fromU32 (BitVec.ofNat 32 (info.max_entry_ttl.val - 1))) := by
  have seq := ((Meter.ledgerSequence ctx).invoke_iff rates first s
    (.ok ctx.sequence)).mpr ⟨charged₁, rfl⟩
  have deadline := (Deadline.import_success info ctx sequence ttl rates second _ bits).mpr
    ⟨charged₂, ok⟩
  obtain ⟨value, bound, result, _⟩ := Remaining.sdk ctx rates first second s _ seq deadline
  have sdk := (Deadline.sdk_from_extraction info ctx sequence ttl rates second _ bits charged₂ ok).2
  rw [sdk] at bound
  cases Except.ok.inj bound
  exact result

end LedgerLink
#assert_module_standard_axioms
#emit_soroban_theorem_type LedgerLink.linked
