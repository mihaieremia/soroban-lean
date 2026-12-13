import Direct

namespace X3Direct

/-- Only fields passed directly to a mutable helper by the three extracted graphs.
    No assertion about hidden effects of callees is made here. -/
theorem mutable (method field helper : String)
    (member : (method, field, helper) ∈ sites) (isMut : helper = "try_borrow_mut") :
    field = "events" ∨ field = "disable_tracing" := by
  subst helper
  simp [sites] at member
  grind

/-- Count sites, not runtime calls. Each borrow can itself fail. -/
theorem borrow_sites :
    sites.map (fun x => (x.2.1, x.2.2)) =
     [("ledger", "try_borrow_or_err_with"), ("disable_tracing", "try_borrow"),
      ("events", "try_borrow_mut"), ("diagnostic_level", "try_borrow_or_err"),
      ("disable_tracing", "try_borrow_mut"), ("disable_tracing", "try_borrow_mut")] := by
  decide

/-- A successful final write clears the disable flag even if the entry flag
    was already set. A failed final borrow retains the shadow result. -/
theorem debug_effect (first last flag : Bool) (shadow : Bool → Bool) :
    debug first last shadow flag = if last then false else shadow (first || flag) := by
  cases first <;> rfl

theorem clear (first flag : Bool) (shadow : Bool → Bool) :
    debug first true shadow flag = false := by rfl

end X3Direct
#assert_module_standard_axioms
#emit_soroban_theorem_type X3Direct.mutable
#emit_soroban_theorem_type X3Direct.borrow_sites
#emit_soroban_theorem_type X3Direct.debug_effect
#emit_soroban_theorem_type X3Direct.clear
