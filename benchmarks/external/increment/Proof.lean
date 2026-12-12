import Root

open Aeneas Aeneas.Std Result
open soroban_increment_contract

namespace IncrementProof

private theorem successor (n : Std.U32) (fits : n.val + 1 ≤ Std.U32.max) :
    ∃ r : Std.U32, n + 1#u32 = ok r ∧ r.val = n.val + 1 := by
  have h := Std.U32.add_spec (x := n) (y := 1#u32) fits
  cases eq : n + 1#u32 using Result.cases <;> simp [eq] at h
  rename_i r
  exact ⟨r, rfl, h⟩

private theorem bind_step {α β : Type} (x : Stateful.Result α) (f : α → Stateful.Result β) (s : Snapshot) :
    (x >>= f) s = Aeneas.Std.bind (x s) (fun (v, t) => f v t) := rfl

private theorem lift_step {α : Type} (x : Result α) (s : Snapshot) :
    (liftM x : Stateful.Result α) s = Aeneas.Std.bind x (fun v => ok (v, s)) := rfl

private theorem pure_step {α : Type} (x : α) (s : Snapshot) :
    (pure x : Stateful.Result α) s = ok (x, s) := rfl

/-- Both interpretations of the extracted body agree on the return value.
    State records the single write and the TTL request separately. -/
theorem increment (before : Option Std.U32)
    (fits : (before.getD 0#u32).val + 1 ≤ Std.U32.max) :
    ∃ r : Std.U32, IncrementContract.increment before = ok r ∧
      Stateful.IncrementContract.increment before ⟨before, none⟩ =
        ok (r, ⟨some r, some (50#u32, 100#u32)⟩) ∧
      r.val = (before.getD 0#u32).val + 1 := by
  obtain ⟨r, add, value⟩ := successor _ fits
  refine ⟨r, ?_, ?_, value⟩
  · cases before <;> simp at add <;> simp [IncrementContract.increment, COUNTER, COUNTER.SYMBOL,
      soroban_sdk.symbol.Symbol.short, soroban_sdk.env.Env.storage, soroban_sdk.storage.Storage.instance,
      soroban_sdk.storage.Instance.get, soroban_sdk.storage.Instance.set, soroban_sdk.storage.Instance.extend_ttl,
      soroban_sdk.env.Env.logs, soroban_sdk.logs.Logs.add, soroban_sdk.env.IntoVal.Blanket.into_val, lift, add]
  · cases before <;> simp at add <;> simp [Stateful.IncrementContract.increment, Stateful.COUNTER, Stateful.COUNTER.SYMBOL,
      soroban_sdk.symbol.Symbol.short, soroban_sdk.env.Env.storage, soroban_sdk.storage.Storage.instance,
      Stateful.soroban_sdk.storage.Instance.get, Stateful.soroban_sdk.storage.Instance.set,
      Stateful.soroban_sdk.storage.Instance.extend_ttl, soroban_sdk.env.Env.logs,
      soroban_sdk.logs.Logs.add, soroban_sdk.env.IntoVal.Blanket.into_val, lift,
      Stateful.ok, add, bind_step, lift_step, pure_step, -bind_pure_comp]

/-- A successful call relates the returned value and committed state. -/
theorem committed (before : Option Std.U32) (result : Std.U32) (after : Snapshot)
    (fits : (before.getD 0#u32).val + 1 ≤ Std.U32.max)
    (success : Stateful.IncrementContract.increment before ⟨before, none⟩ = ok (result, after)) :
    IncrementContract.increment before = ok result ∧
    result.val = (before.getD 0#u32).val + 1 ∧ after.counter = some result ∧
    after.request = some (50#u32, 100#u32) := by
  obtain ⟨r, native, stateful, value⟩ := increment before fits
  rw [stateful] at success
  simp only [ok.injEq, Prod.mk.injEq] at success
  obtain ⟨rfl, rfl⟩ := success
  exact ⟨native, value, rfl, rfl⟩

theorem absent_witness :
    ∃ r : Std.U32, IncrementContract.increment none = ok r ∧
      Stateful.IncrementContract.increment none ⟨none, none⟩ =
        ok (r, ⟨some r, some (50#u32, 100#u32)⟩) ∧ r.val = 1 :=
  by simpa using increment none (by simp [Std.U32.max, Std.U32.numBits])

#assert_module_standard_axioms
#emit_soroban_theorem_type IncrementProof.increment
#emit_soroban_theorem_type IncrementProof.committed
#emit_soroban_theorem_type IncrementProof.absent_witness

end IncrementProof
