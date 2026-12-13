import SorobanLean.Host.Meter
import SorobanLean.Host.Value
import SorobanLean.SDK.Ledger

/-! Protocol 30 context import x.8. The caller supplies a present ledger
record, schedule and consumed fuel. This is the ordinary modeled charge
trace, with successful VM setup and no shadow metering or refunds. -/
namespace SorobanLean.Host.LedgerImport
open LedgerContext

def invoke (info : Info) (rates : Meter.Schedule) (fuel : UInt64) (s : Budget.State) :
    Except HostError Value.Word × Budget.State :=
  let (result, next) := (Meter.maxLiveUntil info).invoke rates fuel s
  (match result with
    | .error e => .error e
    | .ok (.error .internalError) => .error (.hostError 2 7)
    | .ok (.ok n) => .ok (Value.fromU32 n), next)

theorem success_iff (info : Info) (rates : Meter.Schedule) (fuel : UInt64)
    (s : Budget.State) (bits : BitVec 32) :
    (invoke info rates fuel s).1 = .ok (Value.fromU32 bits) ↔
      Meter.Fits s ((Meter.maxLiveUntil info).trace rates fuel) ∧
      checkedLiveUntilLedger info.sequence info.maxEntryTtl = some bits := by
  have inj : Function.Injective Value.fromU32 := by
    intro x y h
    simpa using congrArg Value.tryU32 h
  rw [← Meter.run_iff _ _ (by simp [Meter.Call.trace])]
  unfold invoke Meter.Call.invoke
  cases Budget.run s ((Meter.maxLiveUntil info).trace rates fuel) with
  | mk r next =>
    cases r <;> cases h : checkedLiveUntilLedger info.sequence info.maxEntryTtl <;>
      simp [Except.map, Meter.maxLiveUntil, getMaxLiveUntilLedger, h, inj.eq_iff]

theorem error_iff (info : Info) (rates : Meter.Schedule) (fuel : UInt64)
    (s : Budget.State) (e : HostError) :
    (invoke info rates fuel s).1 = .error e ↔
      (Budget.run s ((Meter.maxLiveUntil info).trace rates fuel)).1 = .error e ∨
      (Meter.Fits s ((Meter.maxLiveUntil info).trace rates fuel) ∧
       checkedLiveUntilLedger info.sequence info.maxEntryTtl = none ∧
       e = .hostError 2 7) := by
  rw [← Meter.run_iff _ _ (by simp [Meter.Call.trace])]
  unfold invoke Meter.Call.invoke
  cases Budget.run s ((Meter.maxLiveUntil info).trace rates fuel) with
  | mk r next =>
    cases r <;> cases h : checkedLiveUntilLedger info.sequence info.maxEntryTtl <;>
      simp [Except.map, Meter.maxLiveUntil, getMaxLiveUntilLedger, h, eq_comm]

theorem budget_after (info : Info) (rates : Meter.Schedule) (fuel : UInt64)
    (s : Budget.State) :
    (invoke info rates fuel s).2 =
      (Budget.run s ((Meter.maxLiveUntil info).trace rates fuel)).2 := by
  unfold invoke Meter.Call.invoke
  cases Budget.run s ((Meter.maxLiveUntil info).trace rates fuel)
  rfl

theorem sdk_success (info : Info) (rates : Meter.Schedule) (fuel : UInt64)
    (s : Budget.State) (word : Value.Word)
    (h : (invoke info rates fuel s).1 = .ok word) :
    ∃ bits, Value.tryU32 word = some bits ∧
      SorobanLean.SDK.Ledger.max_live_until_ledger (some info) = .ok (UInt32.ofBitVec bits) ∧
      SorobanLean.SDK.Storage.max_ttl (some info) =
        .ok (UInt32.ofNat (info.maxEntryTtl.toNat - 1)) := by
  have canon : ∃ bits, word = Value.fromU32 bits := by
    unfold invoke at h
    revert h
    generalize (Meter.maxLiveUntil info).invoke rates fuel s = pair
    obtain ⟨res, _⟩ := pair
    cases res with
    | error => simp
    | ok v =>
      cases v with
      | error e => cases e; simp
      | ok bits => exact fun hh => ⟨bits, (Except.ok.inj hh).symm⟩
  obtain ⟨bits, rfl⟩ := canon
  have valid := ((success_iff info rates fuel s bits).mp h).2
  have host : getMaxLiveUntilLedger (some info) = .ok bits := by
    simp [getMaxLiveUntilLedger, valid]
  exact ⟨bits, Value.tryU32_fromU32 bits, by rw [SorobanLean.SDK.Ledger.max_live_until_ledger, host]; rfl,
    SorobanLean.SDK.Storage.max_ttl_of_host_deadline info bits host⟩

end SorobanLean.Host.LedgerImport
#assert_module_standard_axioms
