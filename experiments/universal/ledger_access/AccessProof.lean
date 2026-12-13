import LedgerAccess
import SorobanLean.Host.Error
import SorobanLean.Host.GuestAbi
import SorobanLean.ProofAudit

/-!
Enforcing-mode projection of Footprint::enforce_access at the boundary
after MeteredOrdMap::get. Its lookup may fail. Neither lookup success nor
a nonempty footprint is assumed by the access decision. An instance slot
is private to the frame, so the slot lemmas apply to ledger entries only.

The downstream operations use the existing decoded Storage semantics.
Their continuations are model computations, not Rust extractions. Actual
key conversion, lookup, charges, error decoration, and commit stay separate.
-/
namespace SorobanUniversal.LedgerAccess
open SorobanLean.Host

variable {C K V ε α : Type}

def encode : Storage.Access → Access
  | .readOnly => .read
  | .readWrite => .write

def toHost : Failure HostError → HostError
  | .lookup e => e
  | .exceededLimit => .hostError 3 5

/-- Actual word produced by the extracted tuple-to-HostError path, decoded
by the guest ABI model. No claim that a denial reaches the guest as a value. -/
theorem denial_payload :
    GuestAbi.immediate denialWord.toBitVec = .ok (.error ⟨3, 5⟩) := by rfl

/-- A metered lookup failure short-circuits even a read request. -/
theorem lookup_failure (e : ε) (request : Access) :
    enforce (.error e) request = .error (.lookup e) := by
  cases request <;> rfl

theorem decision (entry : Option Storage.Access) (request : Storage.Access) :
    enforce (ε := ε) (.ok (entry.map encode)) (encode request) =
      if request.permits entry then .ok () else .error .exceededLimit := by
  rcases entry with _ | (_ | _) <;> cases request <;> rfl

/-- The state after lookup, including retained debits, passes through the
decision unchanged. This says nothing about how many units the lookup costs. -/
def checked {S : Type} (out : Except HostError (Option Access) × S) (request : Access) :
    Except HostError Unit × S :=
  ((enforce out.1 request).mapError toHost, out.2)

theorem metered_decision {S : Type} (out : Except HostError (Option Storage.Access) × S)
    (request : Storage.Access) :
    checked (out.1.map (Option.map encode), out.2) (encode request) =
      ((match out.1 with
        | .error e => .error e
        | .ok declared =>
          if request.permits declared then .ok () else .error (.hostError 3 5)), out.2) := by
  rcases out with ⟨e | declared, s⟩
  · simp [checked, Except.map, lookup_failure, Except.mapError, toHost]
  · simp only [checked, Except.map, decision]
    split <;> rfl

theorem denied_nonrecoverable (entry : Option Storage.Access) (request : Storage.Access)
    (denied : request.permits entry = false) :
    (enforce (ε := HostError) (.ok (entry.map encode)) (encode request)).mapError toHost =
      .error (HostError.ofStorageError .exceededLimit) ∧
    (HostError.ofStorageError .exceededLimit).recoveryCode = none := by
  rw [decision, denied]
  exact ⟨rfl, HostError.recoveryCode_storage_exceededLimit⟩

/-- Given the decoded footprint at a ledger key, the extracted decision
agrees with the SDK-facing storage guard on permission and failure. -/
theorem ledger_guard (ctx : Storage.Context C K) (slot : Storage.Slot C K)
    (ledger : slot.durability ≠ .instance) (request : Storage.Access) :
    (enforce (ε := HostError) (.ok ((ctx.footprint slot).map encode)) (encode request)).mapError
      toHost = (Storage.enforce ctx slot request).mapError HostError.ofStorageError := by
  rw [decision]
  simp only [Storage.enforce, ledger, decide_false, Bool.false_or]
  split <;> rfl

def gate (ctx : Storage.Context C K) (slot : Storage.Slot C K)
    (request : Storage.Access) (next : Except Storage.Error α) : Except HostError α := do
  (enforce (.ok ((ctx.footprint slot).map encode)) (encode request)).mapError toHost
  next.mapError HostError.ofStorageError

variable (ctx : Storage.Context C K) (state : Storage.State C K V)
    (durability : Storage.Durability) (key : K)

theorem get_refines (ledger : durability ≠ .instance) :
    gate ctx (ctx.slot durability key) .readOnly
      (match Storage.valueAt state (ctx.slot durability key) with
      | some v => .ok v
      | none => .error .missingValue) =
    (Storage.getContractData ctx state durability key).mapError HostError.ofStorageError := by
  unfold gate
  rw [ledger_guard ctx _ ledger, Storage.get_contract_data_spec]
  cases Storage.enforce ctx (ctx.slot durability key) .readOnly <;> rfl

theorem has_refines (ledger : durability ≠ .instance) :
    gate ctx (ctx.slot durability key) .readOnly
      (.ok (Storage.valueAt state (ctx.slot durability key)).isSome) =
    (Storage.hasContractData ctx state durability key).mapError HostError.ofStorageError := by
  unfold gate
  rw [ledger_guard ctx _ ledger, Storage.has_contract_data_spec]
  cases Storage.enforce ctx (ctx.slot durability key) .readOnly <;> rfl

variable [DecidableEq C] [DecidableEq K]

theorem put_refines (ledger : durability ≠ .instance) (v : V) :
    let slot := ctx.slot durability key
    let ttl := (state slot).elim (ctx.ttlForNewEntry durability) Storage.Entry.liveUntilLedger
    gate ctx slot .readWrite (.ok (Storage.updateSlot state slot (some ⟨v, ttl⟩))) =
      (Storage.putContractData ctx state durability key v).mapError HostError.ofStorageError := by
  dsimp only
  unfold gate
  rw [ledger_guard ctx _ ledger, Storage.put_contract_data_spec]
  cases Storage.enforce ctx (ctx.slot durability key) .readWrite <;> rfl

theorem del_refines (ledger : durability ≠ .instance) :
    gate ctx (ctx.slot durability key) .readWrite
      (.ok (Storage.updateSlot state (ctx.slot durability key) none)) =
    (Storage.delContractData ctx state durability key).mapError HostError.ofStorageError := by
  unfold gate
  rw [ledger_guard ctx _ ledger, Storage.del_contract_data_spec]
  cases Storage.enforce ctx (ctx.slot durability key) .readWrite <;> rfl

/-- Both TTL imports check their own argument ranges before reading. If
their argument checks pass, footprint denial takes precedence over any
missing, expired or malformed entry. A read-only footprint suffices for
this access decision, even when the subsequent TTL operation mutates TTL. -/
theorem ttl_denied (ledger : durability ≠ .instance)
    (time : Storage.LedgerTime) (threshold extendTo minExtension maxExtension : UInt32)
    (denied : enforce (ε := HostError) (.ok ((ctx.footprint (ctx.slot durability key)).map encode))
      .read = .error .exceededLimit) :
    Storage.extendContractDataTtl ctx state time durability key threshold extendTo =
      (if extendTo.toNat < threshold.toNat then .error .invalidInput else .error .exceededLimit) ∧
    Storage.extendContractDataTtlV2 ctx state time durability key extendTo minExtension maxExtension =
      (if maxExtension.toNat < minExtension.toNat then .error .invalidInput
       else .error .exceededLimit) := by
  have guard : Storage.enforce ctx (ctx.slot durability key) .readOnly = .error .exceededLimit := by
    change enforce (ε := HostError) _ (encode .readOnly) = _ at denied
    rw [decision] at denied
    unfold Storage.enforce
    have h : (ctx.slot durability key).durability ≠ .instance := ledger
    simp only [h, decide_false, Bool.false_or]
    cases p : Storage.Access.readOnly.permits (ctx.footprint (ctx.slot durability key)) <;>
      simp [p] at denied ⊢
  rw [Storage.extend_contract_data_ttl_spec, Storage.extend_contract_data_ttl_v2_spec]
  simp [ledger, Storage.prepareTtl, guard, Except.map]

end SorobanUniversal.LedgerAccess
#assert_module_standard_axioms
#audit_local_soroban_theorem SorobanUniversal.LedgerAccess.denial_payload
#emit_soroban_theorem_type SorobanUniversal.LedgerAccess.denial_payload
#audit_local_soroban_theorem SorobanUniversal.LedgerAccess.lookup_failure
#emit_soroban_theorem_type SorobanUniversal.LedgerAccess.lookup_failure
#audit_local_soroban_theorem SorobanUniversal.LedgerAccess.decision
#emit_soroban_theorem_type SorobanUniversal.LedgerAccess.decision
#audit_local_soroban_theorem SorobanUniversal.LedgerAccess.metered_decision
#emit_soroban_theorem_type SorobanUniversal.LedgerAccess.metered_decision
#audit_local_soroban_theorem SorobanUniversal.LedgerAccess.denied_nonrecoverable
#emit_soroban_theorem_type SorobanUniversal.LedgerAccess.denied_nonrecoverable
#audit_local_soroban_theorem SorobanUniversal.LedgerAccess.ledger_guard
#emit_soroban_theorem_type SorobanUniversal.LedgerAccess.ledger_guard
#audit_local_soroban_theorem SorobanUniversal.LedgerAccess.get_refines
#emit_soroban_theorem_type SorobanUniversal.LedgerAccess.get_refines
#audit_local_soroban_theorem SorobanUniversal.LedgerAccess.has_refines
#emit_soroban_theorem_type SorobanUniversal.LedgerAccess.has_refines
#audit_local_soroban_theorem SorobanUniversal.LedgerAccess.put_refines
#emit_soroban_theorem_type SorobanUniversal.LedgerAccess.put_refines
#audit_local_soroban_theorem SorobanUniversal.LedgerAccess.del_refines
#emit_soroban_theorem_type SorobanUniversal.LedgerAccess.del_refines
#audit_local_soroban_theorem SorobanUniversal.LedgerAccess.ttl_denied
#emit_soroban_theorem_type SorobanUniversal.LedgerAccess.ttl_denied
