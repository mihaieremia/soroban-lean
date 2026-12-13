import Prepaid

namespace GuestBound
open SorobanLean.Host Budget LedgerIntegration

def entry (n : UInt64) : State :=
  ⟨⟨100000000,n,n⟩,⟨41943040,1278723,1278723⟩⟩

def ctx : LedgerContext.Info := ⟨30,100,0,Vector.replicate 32 0,10000⟩

private def fuel (x : UInt64) := Meter.request Meter.defaults .WasmInsnExec none x
private def dispatch := Meter.request Meter.defaults .DispatchHostFunction

private theorem small {x : Nat} (h : x ≤ 100000000) : (UInt64.ofNat x).toNat = x :=
  UInt64.toNat_ofNat_of_lt (Nat.lt_of_le_of_lt h (by decide : 100000000 < UInt64.size))

private theorem debit (n : UInt64) (r : Request) (c : Nat)
    (shape : r.input.isSome = r.expectsInput)
    (cpu : (r.cpu.evaluate r.iterations r.input).toNat = c)
    (mem : r.memory.evaluate r.iterations r.input = 0)
    (ok : n.toNat + c ≤ 100000000) :
    charge (entry n) r = (.ok (), entry (UInt64.ofNat (n.toNat + c))) := by
  have fit : (r.cpuAfter (entry n)).net ≤ (entry n).cpu.limit := by
    rw [UInt64.le_iff_toNat_le, Request.cpuAfter, Dimension.add, saturate_spec, cpu]
    exact Nat.le_trans (Nat.min_le_left _ _) ok
  have free : r.memoryAfter (entry n) = (entry n).memory := by
    rw [Request.memoryAfter, mem]; rfl
  rw [(success_iff _ _).mpr ⟨shape,fit, by rw [free]; exact (by decide : (1278723 : UInt64) ≤ 41943040)⟩, free]
  have lt : n.toNat + c ≤ ceiling := Nat.le_trans ok (by decide)
  have net : n ≤ UInt64.ofNat (n.toNat + c) := by
    rw [UInt64.le_iff_toNat_le, small ok]
    omega
  simp only [entry, Request.cpuAfter, Dimension.add, cpu, saturate, Nat.min_eq_left lt, UInt64.max_def, net, ↓reduceIte]

private theorem over (n : UInt64) (r : Request) (c : Nat)
    (shape : r.input.isSome = r.expectsInput)
    (cpu : (r.cpu.evaluate r.iterations r.input).toNat = c)
    (bad : ¬ n.toNat + c ≤ 100000000) :
    charge (entry n) r = (.error (.hostError 7 5), { entry n with cpu := r.cpuAfter (entry n) }) := by
  apply cpu_failure shape
  rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, Request.cpuAfter, Dimension.add, saturate_spec, cpu]
  change 100000000 < min (n.toNat + c) ceiling
  exact lt_min (by omega) (by decide)

private theorem prepared (n : UInt64) :
    157 ≤ ((entry n).fuelRemaining (Meter.defaults .WasmInsnExec).1.constant).toNat ↔
      n.toNat + 628 ≤ 100000000 := by
  change 157 ≤ (UInt64.ofNat (100000000 - n.toNat) / (4 : UInt64)).toNat ↔ _
  rw [UInt64.toNat_div, small (Nat.sub_le _ _)]
  change 157 ≤ (100000000 - n.toNat) / 4 ↔ _
  omega

set_option maxRecDepth 8192
private theorem pair (n t : UInt64) (c : Nat)
    (price : ((fuel t).cpu.evaluate (fuel t).iterations (fuel t).input).toNat = c)
    (enough : n.toNat + c ≤ 100000000) :
    if n.toNat + c + 295 ≤ 100000000 then
      run (entry n) [fuel t,dispatch] = (.ok (), entry (UInt64.ofNat (n.toNat + c + 295)))
    else ∃ e q, run (entry n) [fuel t,dispatch] = (.error e, q) := by
  have zero : (fuel t).memory.evaluate (fuel t).iterations (fuel t).input = 0 := by
    change saturate (0 * t.toNat) = 0
    rw [Nat.zero_mul]
    rfl
  rw [run, debit n (fuel t) c rfl price zero enough]
  let m := UInt64.ofNat (n.toNat + c)
  have size : m.toNat + 295 = n.toNat + c + 295 := by rw [show m.toNat = _ from small enough]
  split
  · have paid := debit m dispatch 295 rfl rfl rfl (by omega)
    rw [size] at paid
    change run (entry m) [dispatch] = _
    rw [run,paid]
    rfl
  · have bad := over m dispatch 295 rfl rfl (by omega)
    exact ⟨_,_,stop_on_error bad []⟩

private theorem failure (n : UInt64) (e : HostError) (q : State)
    (failed : expected ctx Meter.defaults 157 0 (entry n) = (.error e, q)) :
    ∃ err r, specification ctx Meter.defaults 157 0 0 (entry n) = (.error err, r) := by
  unfold specification
  rw [failed]
  change ∃ err r, (finish (.error e) (run q [fuel 0]).1, (run q [fuel 0]).2) = (.error err, r)
  cases run q [fuel 0] with
  | mk status s => cases status <;> exact ⟨_,_,rfl⟩

theorem cutoff (n : UInt64) :
    if n.toNat + 1218 ≤ 100000000 then
      modeled ctx Meter.defaults (entry n) =
        (.ok (some (Value.fromU32 9999)), entry (UInt64.ofNat (n.toNat + 1218)))
    else ∃ e q, modeled ctx Meter.defaults (entry n) = (.error e, q) := by
  unfold modeled
  simp only [prepared]
  by_cases a : n.toNat + 628 ≤ 100000000
  · rw [ite_eq_left a]
    have one := pair n 157 628 rfl a
    have seq : (Meter.ledgerSequence ctx).trace Meter.defaults 157 = [fuel 157,dispatch] := rfl
    by_cases b : n.toNat + 923 ≤ 100000000
    · rw [ite_eq_left (by omega)] at one
      let m := UInt64.ofNat (n.toNat + 923)
      have call : (Meter.ledgerSequence ctx).invoke Meter.defaults 157 (entry n) =
          (.ok (.ok ctx.sequence), entry m) := by
        unfold Meter.Call.invoke
        rw [seq, one]
        rfl
      have mval : m.toNat = n.toNat + 923 := small b
      have two := pair m 0 0 rfl (by omega)
      have deadline : (Meter.maxLiveUntil ctx).trace Meter.defaults 0 = [fuel 0, dispatch] := rfl
      by_cases c : n.toNat + 1218 ≤ 100000000
      · rw [ite_eq_left c]
        rw [ite_eq_left (by omega), show m.toNat + 0 + 295 = n.toNat + 1218 by omega] at two
        let k := UInt64.ofNat (n.toNat + 1218)
        have imp : LedgerImport.invoke ctx Meter.defaults 0 (entry m) =
            (.ok (Value.fromU32 10099), entry k) := by
          unfold LedgerImport.invoke Meter.Call.invoke
          rw [deadline, two]
          rfl
        have done : expected ctx Meter.defaults 157 0 (entry n) =
            (.ok (some (Value.fromU32 9999)), entry k) := by
          simp only [expected,call,imp]
          rfl
        have val : k.toNat = n.toNat + 1218 := small c
        have paid := debit k (fuel 0) 0 rfl rfl rfl (by omega)
        rw [Nat.add_zero, val] at paid
        have ran : run (entry k) [fuel 0] = (.ok (), entry k) := by rw [run,paid]; rfl
        unfold specification
        rw [done]
        simp only [show Meter.request Meter.defaults .WasmInsnExec none 0 = fuel 0 by rfl, ran]
        rfl
      · rw [ite_eq_right c]
        rw [ite_eq_right (by omega)] at two
        obtain ⟨e,q,bad⟩ := two
        have imp : LedgerImport.invoke ctx Meter.defaults 0 (entry m) = (.error e,q) := by
          unfold LedgerImport.invoke Meter.Call.invoke
          rw [deadline,bad]
          rfl
        apply failure n e q
        simp only [expected,call,imp]
    · rw [ite_eq_right (by omega)] at one
      obtain ⟨e,q,bad⟩ := one
      rw [ite_eq_right (by omega)]
      apply failure n e q
      unfold expected Meter.Call.invoke
      rw [seq,bad]
      rfl
  · rw [ite_eq_right a, ite_eq_right (by omega)]
    cases run (entry n) [Meter.request Meter.defaults .WasmInsnExec none 0] with
    | mk status s => cases status <;> exact ⟨_,_,rfl⟩

end GuestBound
#assert_module_standard_axioms
#emit_soroban_theorem_type GuestBound.cutoff
