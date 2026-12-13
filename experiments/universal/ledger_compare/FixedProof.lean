import FixedFlow

namespace SorobanUniversal.LedgerAccess.Compare
open SorobanLean.Host

variable {S : Type} (pay : Nat → S → Except HostError Unit × S)
    (ord : Part → Ordering) (val : S → StateResult S) (s : S)

theorem sizes (p : Part) :
    memCmp p = match p with
    | .account => some 32
    | .trustline => some 77
    | .code => some 36
    | .contract => some 48
    | .key => none
    | .durability => some 4 := by
  cases p <;> rfl

theorem rejected_charge (p : Part) (n : Nat) (e : HostError) (t : S)
    (fixed : memCmp p = some n) (reject : pay n s = (.error e, t)) :
    billedField pay ord val p s = (.error e, t) := by
  simp [billedField, fixed, reject]

theorem contract_cost :
    probe .ContractData .ContractData (billedField pay ord val) s =
    let first := pay 48 s
    match first.1 with
    | .error e => (.error e, first.2)
    | .ok () =>
      match ord .contract with
      | .eq =>
        let value := val first.2
        match value.1 with
        | .ok .eq =>
          let last := pay 4 value.2
          match last.1 with
          | .error e => (.error e, last.2)
          | .ok () => (.ok (ord .durability), last.2)
        | _ => value
      | order => (.ok order, first.2) := by
  rw [contract_data]
  simp only [billedField, memCmp]
  rcases h : pay 48 s with ⟨e | _, t⟩ <;> try rfl
  cases ho : ord .contract <;> rfl

end SorobanUniversal.LedgerAccess.Compare
#assert_module_standard_axioms
#audit_local_soroban_theorem SorobanUniversal.LedgerAccess.Compare.sizes
#emit_soroban_theorem_type SorobanUniversal.LedgerAccess.Compare.sizes
#audit_local_soroban_theorem SorobanUniversal.LedgerAccess.Compare.rejected_charge
#emit_soroban_theorem_type SorobanUniversal.LedgerAccess.Compare.rejected_charge
#audit_local_soroban_theorem SorobanUniversal.LedgerAccess.Compare.contract_cost
#emit_soroban_theorem_type SorobanUniversal.LedgerAccess.Compare.contract_cost
