import MeteredLookup

namespace SorobanUniversal.LedgerAccess
open SorobanLean.Host

/-- Composition starts at the result of find, including all its effects.
The continuation receives the MemCpy byte count, not the CPU fee.
Deref and slice indexing use admitted references. -/
theorem checked_lookup {S : Type} (search : Except HostError (Option Nat) × S)
    (pay : Nat → S → Except HostError Unit × S) (slot : Nat → Option Storage.Access)
    (request : Storage.Access) :
    checked (lookup search pay (fun i => (slot i).map encode)) (encode request) =
    match search.1 with
    | .error e => (.error e, search.2)
    | .ok none => (.error (HostError.ofStorageError .exceededLimit), search.2)
    | .ok (some i) =>
      let charged := pay 25 search.2
      match charged.1 with
      | .error e => (.error e, charged.2)
      | .ok () =>
        match slot i with
        | none => (.error (.hostError 4 7), charged.2)
        | some a =>
          (if request.permits (some a) then .ok ()
           else .error (HostError.ofStorageError .exceededLimit), charged.2) := by
  rcases search with ⟨e | (_ | i), s⟩
  · cases request <;> rfl
  · cases request <;> rfl
  · simp only [lookup]
    rcases h : pay 25 s with ⟨e | _, t⟩
    · cases request <;> rfl
    · cases hs : slot i with
      | none => cases request <;> rfl
      | some a => cases a <;> cases request <;> rfl

theorem bad_index_payload :
    GuestAbi.immediate (BitVec.ofNat 64 (7 * 2^32 + 4 * 2^8 + 3)) =
      .ok (.error ⟨4, 7⟩) := by rfl

end SorobanUniversal.LedgerAccess
#assert_module_standard_axioms
#audit_local_soroban_theorem SorobanUniversal.LedgerAccess.checked_lookup
#emit_soroban_theorem_type SorobanUniversal.LedgerAccess.checked_lookup
#audit_local_soroban_theorem SorobanUniversal.LedgerAccess.bad_index_payload
#emit_soroban_theorem_type SorobanUniversal.LedgerAccess.bad_index_payload
