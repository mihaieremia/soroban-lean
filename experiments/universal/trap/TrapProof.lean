import TrapFlow

namespace TrapTransport
variable {K : Type} {P : K → Type} [DecidableEq K] {S : Type}

theorem recovered (frame : Option Nat) (want : K) (x : Sigma P) :
    execute (want := want) frame validation (.input x) =
      some (.done (downcast want x)) := by
  cases frame <;> by_cases h : x.fst = want <;>
    simp [execute, validation, step, reason, code, intoHost, downcast, unbox, h]

theorem exact_payload (frame : Option Nat) (want : K) (e : P want) :
    execute (want := want) (P := P) frame validation (.input ⟨want, e⟩) =
      some (.done (.found e)) := by
  rw [recovered]
  simp [downcast, unbox]

theorem wrong_type (frame : Option Nat) (want actual : K) (e : P actual) (hne : actual ≠ want) :
    execute (want := want) (P := P) frame validation (.input ⟨actual, e⟩) =
      some (.done .mismatch) := by
  rw [recovered]
  simp [downcast, hne]

theorem no_panic (want : K) (trap : Reason P) :
    take want trap ≠ .panic := by
  cases trap with
  | host box =>
    by_cases h : box.fst = want <;> simp [take, intoHost, downcast, unbox, h]
  | _ => simp [take, intoHost]

theorem routed (frame : Option Nat) (want : K) (x : Sigma P) :
    code (reason (route frame x)) = none ∧
    execute (want := want) frame validation (.input x) =
      some (.done (take want (reason (route frame x)))) := by
  rw [recovered]
  cases frame <;> exact ⟨rfl, rfl⟩

/-- End-to-end projected payload, without assuming that caller settlement
succeeds. The state returned by the log operation remains observable. -/
theorem caller (frame : Option Nat) (want : K) (c : Caller (P want) S)
    (symbol : Word) (e : P want) (s : S) :
    finish want c diagnostic fields symbol (reason (route frame (P := P) ⟨want, e⟩)) s =
    match c.borrow s with
    | (some borrowError, u) => (.error borrowError, u)
    | (none, u) =>
      match c.returnFuel u with
      | (some fuelError, v) => (.error fuelError, v)
      | (none, v) => (.error e, c.log "VM call trapped with HostError" [symbol, c.errorWord e] v) := by
  have ⟨noCode, projected⟩ := routed frame want (P := P) ⟨want, e⟩
  rw [exact_payload] at projected
  have restored := (State.done.inj (Option.some.inj projected)).symm
  unfold finish
  simp only [observe, noCode, restored, fields, diagnostic, List.map_cons, List.map_nil]
  cases c.borrow s with
  | mk r u =>
    cases r with
    | some => rfl
    | none =>
      cases h : c.returnFuel u with
      | mk t v => cases t <;> simp only [h]

end TrapTransport
#assert_module_standard_axioms
#emit_soroban_theorem_type TrapTransport.recovered
#emit_soroban_theorem_type TrapTransport.exact_payload
#emit_soroban_theorem_type TrapTransport.wrong_type
#emit_soroban_theorem_type TrapTransport.no_panic
#emit_soroban_theorem_type TrapTransport.routed
#emit_soroban_theorem_type TrapTransport.caller
