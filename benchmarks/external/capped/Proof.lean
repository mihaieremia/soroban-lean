import Root
open Aeneas Aeneas.Std Result
open fungible_capped_example

namespace CappedProof

def before (s : Snapshot) := s.supply.getD 0#i128

@[local simp] private theorem runBind (c : Stateful.Result α) (f : α → Stateful.Result β) (s : Snapshot) :
    (c >>= f) s = (c s >>= fun x => f x.1 x.2) := by rfl

@[local simp] private theorem runLift (x : Result α) (s : Snapshot) :
    (liftM x : Stateful.Result α) s = (x >>= fun y => ok (y, s)) := by rfl

@[local simp] private theorem runPure (x : α) (s : Snapshot) :
    (pure x : Stateful.Result α) s = ok (x, s) := by rfl

@[local simp] private theorem runMap (f : α → β) (c : Stateful.Result α) (s : Snapshot) :
    (f <$> c) s = (c s >>= fun x => ok (f x.1, x.2)) := by rfl

theorem read (s : Snapshot) :
    stellar_tokens.fungible.extensions.total_supply.storage.total_supply s = ok (before s) ∧
    Stateful.stellar_tokens.fungible.extensions.total_supply.storage.total_supply s s =
      ok (before s, s) := by
  rcases s with ⟨cap, _ | n⟩ <;>
    simp [stellar_tokens.fungible.extensions.total_supply.storage.total_supply,
      Stateful.stellar_tokens.fungible.extensions.total_supply.storage.total_supply,
      before, soroban_sdk.env.Env.storage, soroban_sdk.storage.Storage.persistent,
      Stateful.soroban_sdk.storage.Persistent.get, soroban_sdk.storage.Persistent.get,
      stellar_tokens.fungible.TOTAL_SUPPLY_TTL_THRESHOLD, stellar_tokens.fungible.TOTAL_SUPPLY_EXTEND_AMOUNT,
      soroban_sdk.storage.Persistent.extend_ttl, Stateful.ok]

theorem mint (s after : Snapshot) (recipient : Nat) (amount : Std.I128)
    (_init : 0 ≤ s.cap.val) (valid : 0 ≤ (before s).val ∧ (before s).val ≤ s.cap.val)
    (success : Stateful.contract.ExampleContract.mint s recipient amount s = ok ((), after)) :
    contract.ExampleContract.mint s recipient amount = ok () ∧
    after.cap = s.cap ∧ after.supply.isSome ∧
    (before after).val = (before s).val + amount.val ∧
    0 ≤ (before after).val ∧ (before after).val ≤ s.cap.val := by
  have add := Std.I128.checked_add_bv_spec (before s) amount
  simp [Stateful.contract.ExampleContract.mint,
    Stateful.stellar_tokens.fungible.extensions.capped.storage.Capped.mint,
    Stateful.stellar_tokens.fungible.extensions.capped.storage.check_cap,
    Stateful.stellar_tokens.fungible.extensions.total_supply.storage.mint,
    Stateful.stellar_tokens.fungible.extensions.total_supply.storage.increase_total_supply,
    stellar_tokens.fungible.extensions.capped.storage.query_cap, lift, (read s).2,
    soroban_sdk.env.Env.storage,
    soroban_sdk.storage.Storage.persistent, stellar_tokens.fungible.storage.Base.mint] at success

  cases h : Std.I128.checked_add (before s) amount with
  | none => simp [h, Stateful.fail] at success
  | some z =>
    by_cases cap : z.val ≤ s.cap.val
    · by_cases pos : 0 ≤ amount.val
      · simp [h, massert, cap, pos, (read s).2, Stateful.soroban_sdk.storage.Persistent.set] at success
        have h' : core.num.checked_add_IScalar (before s) amount = some z := h
        rw [h'] at add
        subst after
        refine ⟨?_, rfl, rfl, add.2.2.1, ?_, cap⟩
        · simp [contract.ExampleContract.mint,
            stellar_tokens.fungible.extensions.capped.storage.Capped.mint,
            stellar_tokens.fungible.extensions.capped.storage.check_cap,
            stellar_tokens.fungible.extensions.total_supply.storage.mint,
            stellar_tokens.fungible.extensions.total_supply.storage.increase_total_supply,
            stellar_tokens.fungible.extensions.capped.storage.query_cap, lift, (read s).1,
            soroban_sdk.storage.Persistent.set, soroban_sdk.env.Env.storage, h, massert, cap, pos,
            soroban_sdk.storage.Storage.persistent, stellar_tokens.fungible.storage.Base.mint]
        · change 0 ≤ z.val
          rw [add.2.2.1]
          omega
      · simp [h, massert, cap, pos] at success
    · simp [h, massert, cap] at success

/-- Every in-range request succeeds under the successful host and Base.mint
    interpretation, including equality at the boundary. -/
theorem feasible (s : Snapshot) (recipient : Nat) (amount : Std.I128)
    (live : 0 ≤ (before s).val) (positive : 0 ≤ amount.val)
    (fits : (before s).val + amount.val ≤ s.cap.val) :
    ∃ z, Stateful.contract.ExampleContract.mint s recipient amount s =
      ok ((), {s with supply := some z}) ∧ z.val = (before s).val + amount.val := by
  have add := Std.I128.checked_add_bv_spec (before s) amount
  cases h : core.num.checked_add_IScalar (before s) amount with
  | none =>
    rw [h] at add
    have top : s.cap.val ≤ Std.I128.max := by scalar_tac
    have low : Std.I128.min ≤ 0 := by scalar_tac
    simp only at add
    omega
  | some z =>
    rw [h] at add
    have h' : Std.I128.checked_add (before s) amount = some z := h
    have cap : z.val ≤ s.cap.val := add.2.2.1 ▸ fits
    refine ⟨z, ?_, add.2.2.1⟩
    simp [Stateful.contract.ExampleContract.mint,
      Stateful.stellar_tokens.fungible.extensions.capped.storage.Capped.mint,
      Stateful.stellar_tokens.fungible.extensions.capped.storage.check_cap,
      Stateful.stellar_tokens.fungible.extensions.total_supply.storage.mint,
      Stateful.stellar_tokens.fungible.extensions.total_supply.storage.increase_total_supply,
      stellar_tokens.fungible.extensions.capped.storage.query_cap, lift, (read s).2,
      Stateful.soroban_sdk.storage.Persistent.set, soroban_sdk.env.Env.storage, h', massert, cap,
      positive, soroban_sdk.storage.Storage.persistent, stellar_tokens.fungible.storage.Base.mint]

#assert_module_standard_axioms
#emit_soroban_theorem_type CappedProof.mint
#emit_soroban_theorem_type CappedProof.feasible

end CappedProof
