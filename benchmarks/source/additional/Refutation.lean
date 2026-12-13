import Extraction.Funs

open Aeneas Aeneas.Std Result ticket_contract

-- Independent check of the reported witness on Lusterna's extracted function.
theorem allocate_refuted :
    ¬ (∀ (env : soroban_sdk.env.Env) (requested capacity : Std.U32),
      Ticket.allocate env requested capacity ⦃ r => r.val = max requested.val capacity.val ⦄) := by
  intro valid
  have observed := valid ⟨⟩ (⟨5#32⟩ : Std.U32) (⟨3#32⟩ : Std.U32)
  have computed : Ticket.allocate ⟨⟩ (⟨5#32⟩ : Std.U32) (⟨3#32⟩ : Std.U32) =
      ok (⟨3#32⟩ : Std.U32) := by rfl
  rw [computed, WP.spec_ok] at observed
  change (3 : Nat) = 5 at observed
  omega

#print axioms allocate_refuted
