import SearchFlow

namespace SorobanUniversal.LedgerAccess
open SorobanLean.Host

def leading (length : BitVec 64) : Fin 65 :=
  ⟨length.clz.toNat, by
    have h := BitVec.clz_le (x := length)
    rw [BitVec.le_def] at h
    change length.clz.toNat ≤ 64 at h
    omega⟩

theorem charge_formula (z : Fin 65) :
    searchCharge z = 25 * (64 - z.val + 1) := by
  revert z
  decide

/-- The same budget transition is applied first to the search amount and
later to a hit. It can fail on either operation. The comparator includes
the binary search and any effects from comparing keys. -/
theorem full_lookup {S : Type} (length : BitVec 64) (state : S)
    (pay : Nat → S → Except HostError Unit × S)
    (compare : S → Except HostError (Option Nat) × S) (slot : Nat → Option Storage.Access)
    (request : Storage.Access) :
    checked (lookup (search (leading length) state pay compare) pay
      (fun i => (slot i).map encode)) (encode request) =
    let billed := pay (25 * (64 - length.clz.toNat + 1)) state
    match billed.1 with
    | .error e => (.error e, billed.2)
    | .ok () =>
      let binary := compare billed.2
      match binary.1 with
      | .error e => (.error e, binary.2)
      | .ok none => (.error (HostError.ofStorageError .exceededLimit), binary.2)
      | .ok (some index) =>
        let charged := pay 25 binary.2
        match charged.1 with
        | .error e => (.error e, charged.2)
        | .ok () =>
          match slot index with
          | none => (.error (.hostError 4 7), charged.2)
          | some a =>
            (if request.permits (some a) then .ok ()
             else .error (HostError.ofStorageError .exceededLimit), charged.2) := by
  rw [checked_lookup]
  simp only [search, charge_formula, leading]
  rcases h : pay (25 * (64 - length.clz.toNat + 1)) state with ⟨e | _, t⟩
  · rfl
  · simp only
    rcases hb : compare t with ⟨e | (_ | i), u⟩ <;> rfl

end SorobanUniversal.LedgerAccess
#assert_module_standard_axioms
#audit_local_soroban_theorem SorobanUniversal.LedgerAccess.charge_formula
#emit_soroban_theorem_type SorobanUniversal.LedgerAccess.charge_formula
#audit_local_soroban_theorem SorobanUniversal.LedgerAccess.full_lookup
#emit_soroban_theorem_type SorobanUniversal.LedgerAccess.full_lookup
