import SorobanLean.Host.FrameTtl
import SorobanLean.SDK.EffectfulStorage

/-!
Typed instance edits, current-contract TTL and frame persistence.
The two SDK 30.0.0 Instance extensions (storage.rs) target both the instance
and code. Instance fields do not have independent expiration times. The
decoded, restored model assumes an admitted context and codecs. Resource
charges, guest conversion, self-reentry and Rust correspondence are separate.
-/
namespace SorobanLean.SDK.InstanceTtl
open SorobanLean.Host Host.LedgerState StorageCodecs

variable {κ ν : Type} {ctx : Context} {s t u : State}
    {ext : ContractTtl.Extension} {kc : KeyCodec κ} {vc : ValCodec ν} {key : κ}
    {change : Option ν} {e : HostError}

/-- Both SDK variants use the current contract and a fixed scope. -/
def request (ctx : Context) (ext : ContractTtl.Extension) : FrameTtl.Request :=
  .contract ctx.contractId .both ext

def extend (ext : ContractTtl.Extension) : StorageFrame.Action Unit :=
  fun ctx => FrameTtl.extend (request ctx ext) ctx

def extend_ttl (threshold target : UInt32) : StorageFrame.Action Unit :=
  extend (.threshold threshold target)

def extend_ttl_with_limits (target lo hi : UInt32) : StorageFrame.Action Unit :=
  extend (.limited target lo hi)

theorem threshold_step (ctx : Context) (s : State) (threshold target : UInt32) :
    FrameTtl.step ctx s (request ctx (.threshold threshold target)) =
      extendInstanceTtl ctx s ctx.contractId threshold target := rfl

theorem limits_step (ctx : Context) (s : State) (target lo hi : UInt32) :
    FrameTtl.step ctx s (request ctx (.limited target lo hi)) =
      extendInstanceTtlV2 ctx s ctx.contractId .both target lo hi := rfl

/-- Extending TTL never requires or clears a pending write to the instance map. -/
theorem extend_execution (ctx : Context) (s : State) (ext : ContractTtl.Extension)
    (dirty : Bool) :
    (extend ext ctx dirty).run s =
      match FrameTtl.step ctx s (request ctx ext) with
      | .error cause => (.error cause, s)
      | .ok next => (.ok ((), dirty), next) := rfl

/-- Includes absent and malformed typed records and fields of other contracts. -/
theorem read_after_extend (ok : FrameTtl.step ctx s (request ctx ext) = .ok t)
    (reader : Context) (kc : KeyCodec κ) (vc : ValCodec ν) (key : κ) :
    ledgerGet reader t .instance kc vc key = ledgerGet reader s .instance kc vc key ∧
    ledgerHas reader t .instance kc vc key = ledgerHas reader s .instance kc vc key := by
  unfold request at ok
  rw [FrameTtl.step] at ok
  obtain ⟨_, _, eq⟩ := successfulBind ok
  cases eq
  exact ⟨ledgerGet_congr_slot _ _ _ _ _ _ _ rfl, ledgerHas_congr_slot _ _ _ _ _ _ _ rfl⟩

theorem other_instances (ok : FrameTtl.step ctx s (request ctx ext) = .ok t)
    (other : Auth.ContractId) (different : other ≠ ctx.contractId) :
    t.contractTtl (ContractTtl.slot (.instance other)) =
      s.contractTtl (ContractTtl.slot (.instance other)) := by
  unfold request at ok
  rw [FrameTtl.step] at ok
  obtain ⟨refs, raw, eq⟩ := successfulBind ok
  cases eq
  have done := mapError_eq_ok raw
  change refs (ContractTtl.slot (.instance other)) =
    effectiveReferences s.store s.contractTtl (ContractTtl.slot (.instance other))
  cases ext with
  | threshold th target =>
    exact ContractTtl.extend_both_preserves_other_instances ctx.ttlContext _ refs ctx.time
      ctx.contractId other th target different done
  | limited target lo hi =>
    exact ContractTtl.extend_v2_preserves_other_instances ctx.ttlContext _ refs ctx.time
      ctx.contractId other .both target lo hi different done

/-- The SDK may set a value whose type is itself Option. Only outer none removes. -/
def edit (kc : KeyCodec κ) (vc : ValCodec ν) (key : κ) : Option ν → StorageFrame.Action Unit
  | some value => StorageFrame.putContractData .instance (kc.encode key) (vc.encode value)
  | none => StorageFrame.delContractData .instance (kc.encode key)

def applyEdit (ctx : Context) (s : State) (kc : KeyCodec κ) (vc : ValCodec ν)
    (key : κ) : Option ν → Except HostError State
  | some value => putContractData ctx s .instance (kc.encode key) (vc.encode value)
  | none => delContractData ctx s .instance (kc.encode key)

theorem edit_execution (ctx : Context) (s : State) (kc : KeyCodec κ) (vc : ValCodec ν)
    (key : κ) (change : Option ν) (dirty : Bool) :
    (edit kc vc key change ctx dirty).run s =
      match applyEdit ctx s kc vc key change with
      | .error cause => (.error cause, s)
      | .ok next => (.ok ((), true), next) := by
  cases change with
  | none =>
    cases h : delContractData ctx s .instance (kc.encode key) <;>
      simp [edit, applyEdit, StorageFrame.delContractData, h]
  | some value =>
    cases h : putContractData ctx s .instance (kc.encode key) (vc.encode value) <;>
      simp [edit, applyEdit, StorageFrame.putContractData, Dispatch.Action.bind,
        Dispatch.Action.ret, Dispatch.Action.put, h, pure, bind]

theorem edit_effect (ok : applyEdit ctx s kc vc key change = .ok t) :
    ledgerGet ctx t .instance kc vc key = .ok change ∧
    (∀ slot, slot ≠ ctx.storage.slot .instance (kc.encode key) → t.store slot = s.store slot) ∧
    (∀ id, t.contractTtl (ContractTtl.slot (.instance id)) =
      s.contractTtl (ContractTtl.slot (.instance id))) := by
  cases change with
  | some v =>
    have h := EffectfulStorage.stored_value (ctx := ctx) (kc := kc) (vc := vc)
      (d := .instance) (after := s) (next := t) (key := key) (v := v) ok
    refine ⟨h.1, h.2.2.1, fun id => ?_⟩
    rw [h.2.2.2]
    rfl
  | none =>
    rw [applyEdit] at ok
    obtain ⟨store, raw, eq⟩ := successfulBind ok
    cases eq
    obtain ⟨_, _, del⟩ := successfulBind (mapError_eq_ok raw)
    have deleted := mapError_eq_ok del
    have read := get_after_remove_same ctx.storage s.store store .instance kc vc key deleted
    refine ⟨?_, (Host.Storage.del_contract_data_effect _ _ _ _ _ deleted).2, fun _ => rfl⟩
    simp [ledgerGet, read, Except.mapError]

/-- A concrete transaction with two independently fallible operations and a
late persistence check. Failure at any stage discards tentative field and
lifetime changes. -/
def editAndExtend (kc : KeyCodec κ) (vc : ValCodec ν) (key : κ) (change : Option ν)
    (ext : ContractTtl.Extension) : StorageFrame.Action RuntimeVal :=
  edit kc vc key change *> extend ext *> pure .void

theorem body_execution (ctx : Context) (s : State) (kc : KeyCodec κ) (vc : ValCodec ν)
    (key : κ) (change : Option ν) (ext : ContractTtl.Extension) :
    (editAndExtend kc vc key change ext ctx false).run s =
      match applyEdit ctx s kc vc key change with
      | .error cause => (.error cause, s)
      | .ok next =>
        match FrameTtl.step ctx next (request ctx ext) with
        | .error cause => (.error cause, next)
        | .ok final => (.ok (.void, true), final) := by
  change (Dispatch.Action.bind
    (Dispatch.Action.bind (edit kc vc key change ctx false)
      (fun p => extend ext ctx p.2))
    (fun p => Dispatch.Action.ret (RuntimeVal.void, p.2))).run s = _
  simp only [Dispatch.Action.bind, edit_execution, extend_execution, Dispatch.Action.ret]
  cases applyEdit ctx s kc vc key change with
  | error => rfl
  | ok next => cases h : FrameTtl.step ctx next (request ctx ext) <;> simp only [h]

theorem commit_readback
    (editOk : applyEdit ctx s kc vc key change = .ok t)
    (extended : FrameTtl.step ctx t (request ctx ext) = .ok u)
    (allowed : StorageFrame.persist ctx u true = .ok ()) :
    StorageFrame.runTx ctx (editAndExtend kc vc key change ext) s = (.ok .void, u) ∧
    ledgerGet ctx u .instance kc vc key = .ok change ∧
    ∀ other, other ≠ ctx.contractId →
      u.contractTtl (ContractTtl.slot (.instance other)) =
        s.contractTtl (ContractTtl.slot (.instance other)) := by
  have written := edit_effect editOk
  refine ⟨StorageFrame.commit _ _ _ _ _ true ?_ rfl allowed,
    (read_after_extend extended ctx kc vc key).1.trans written.1,
    fun other diff => (other_instances extended other diff).trans (written.2.2 other)⟩
  simp only [body_execution, editOk, extended]

theorem edit_failure (failed : applyEdit ctx s kc vc key change = .error e)
    (ext : ContractTtl.Extension) :
    StorageFrame.runTx ctx (editAndExtend kc vc key change ext) s =
      (.error e, rollbackChild s s) := by
  apply StorageFrame.rollback ctx _ _ _ (.error e) _ _ rfl
  simp only [body_execution, failed]

theorem extension_failure
    (editOk : applyEdit ctx s kc vc key change = .ok t)
    (failed : FrameTtl.step ctx t (request ctx ext) = .error e) :
    StorageFrame.runTx ctx (editAndExtend kc vc key change ext) s =
      (.error e, rollbackChild s t) := by
  apply StorageFrame.rollback ctx _ _ _ (.error e) _ _ rfl
  simp only [body_execution, editOk, failed]

theorem flush_failure
    (editOk : applyEdit ctx s kc vc key change = .ok t)
    (extended : FrameTtl.step ctx t (request ctx ext) = .ok u)
    (failed : StorageFrame.persist ctx u true = .error e) :
    StorageFrame.runTx ctx (editAndExtend kc vc key change ext) s =
      (.error e, rollbackChild s u) := by
  apply StorageFrame.rollback ctx _ _ _ (.ok (.void, true)) _
  · simp only [body_execution, editOk, extended]
  · have valid : Dispatch.exitResult (.ok .void) = .ok .void := rfl
    simp [StorageFrame.exit, valid, failed, bind, Except.bind]

/-- For a successful extension, compute the instance's own deadline. The
code and reference entries can have different starting deadlines. -/
def deadline (time : Host.Storage.LedgerTime) (old : UInt32) :
    ContractTtl.Extension → UInt32
  | .threshold threshold target =>
    if old.toNat - time.sequence.toNat ≤ threshold.toNat then
      let candidate := UInt32.ofNat (min (time.sequence.toNat + target.toNat) time.maxLiveUntil.toNat)
      if old.toNat < candidate.toNat then candidate else old
    else old
  | .limited target lo hi =>
    let delta := min (min (target.toNat - (old.toNat - time.sequence.toNat)) hi.toNat)
      (time.maxLiveUntil.toNat - old.toNat)
    if delta < lo.toNat then old
    else
      let candidate := UInt32.ofNat (old.toNat + delta)
      if old.toNat < candidate.toNat then candidate else old

theorem deadline_mono (time : Host.Storage.LedgerTime) (old : UInt32)
    (ext : ContractTtl.Extension) :
    old.toNat ≤ (deadline time old ext).toNat := by
  cases ext <;> simp only [deadline] <;> split <;> try exact Nat.le_refl _
  all_goals split <;> first | exact Nat.le_refl _ | exact Nat.le_of_lt (by assumption)

/-- Successful extension needs a live entry, even for a no-op. -/
def Extended {Value : Type} (time : Host.Storage.LedgerTime) (ext : ContractTtl.Extension)
    (before after : Option (Host.Storage.Entry Value)) : Prop :=
  ∃ payload old, before = some ⟨payload, some old⟩ ∧ time.sequence.toNat ≤ old.toNat ∧
    after = some ⟨payload, some (deadline time old ext)⟩

section
variable {C K V : Type} [DecidableEq C] [DecidableEq K]
    {c : Host.Storage.Context C K} {a b : Host.Storage.State C K V}
    {time : Host.Storage.LedgerTime} {d : Host.Storage.Durability} {k : K}
    {threshold target lo hi : UInt32}

/-- Shared timeline for contract metadata and ordinary typed data. -/
theorem threshold_extended
    (raw : Host.Storage.extendContractDataTtl c a time d k threshold target = .ok b) :
    Extended time (.threshold threshold target) (a (c.slot d k)) (b (c.slot d k)) := by
  rw [Host.Storage.extend_contract_data_ttl_spec] at raw
  split at raw
  · contradiction
  split at raw
  · contradiction
  next =>
    obtain ⟨entry, prepared, outcome⟩ := map_eq_ok raw
    obtain ⟨found, live⟩ := Host.Storage.prepare_ttl_requires_live _ _ _ _ _ _ prepared
    refine ⟨entry.value, entry.liveUntil, found, live, ?_⟩
    subst b
    by_cases run : entry.remaining time ≤ threshold.toNat
    · rw [ite_eq_left run, Host.Storage.apply_ttl_at_slot _ _ _ _ found]
      exact congrArg (fun x => some (Host.Storage.Entry.mk entry.value (some x)))
        (ite_eq_left run).symm
    · rw [ite_eq_right run, found]
      exact congrArg (fun x => some (Host.Storage.Entry.mk entry.value (some x)))
        (ite_eq_right run).symm

theorem limited_extended
    (raw : Host.Storage.extendContractDataTtlV2 c a time d k target lo hi = .ok b) :
    Extended time (.limited target lo hi) (a (c.slot d k)) (b (c.slot d k)) := by
  rw [Host.Storage.extend_contract_data_ttl_v2_spec] at raw
  split at raw
  · contradiction
  split at raw
  · contradiction
  next =>
    split at raw
    · contradiction
    next entry prepared =>
      obtain ⟨found, live⟩ := Host.Storage.prepare_ttl_requires_live _ _ _ _ _ _ prepared
      refine ⟨entry.value, entry.liveUntil, found, live, ?_⟩
      dsimp only at raw
      split at raw
      next tooSmall =>
        cases raw
        rw [found, deadline]
        simp only [Host.Storage.TtlEntry.remaining] at tooSmall
        rw [ite_eq_left tooSmall]
      next enough =>
        split at raw
        · contradiction
        next =>
          cases raw
          rw [Host.Storage.apply_ttl_at_slot _ _ _ _ found, deadline]
          simp only [Host.Storage.TtlEntry.remaining] at enough
          rw [ite_eq_right enough]
          rfl

end

private theorem entry_extended {c : ContractTtl.Context} {a b : ContractTtl.State}
    {time : Host.Storage.LedgerTime} {k : ContractTtl.Key}
    (ok : ContractTtl.extendEntry c a time k ext = .ok b) :
    Extended time ext (a (ContractTtl.slot k)) (b (ContractTtl.slot k)) := by
  cases ext with
  | threshold =>
    rw [ContractTtl.extendEntry] at ok
    exact threshold_extended (mapError_eq_ok ok)
  | limited =>
    rw [ContractTtl.extendEntry] at ok
    exact limited_extended (mapError_eq_ok ok)

theorem instance_deadline (ok : FrameTtl.step ctx s (request ctx ext) = .ok t) :
    Extended ctx.time ext (s.contractTtl (ContractTtl.slot (.instance ctx.contractId)))
      (t.contractTtl (ContractTtl.slot (.instance ctx.contractId))) := by
  unfold request at ok
  rw [FrameTtl.step] at ok
  obtain ⟨refs, raw, eq⟩ := successfulBind ok
  cases eq
  have done := mapError_eq_ok raw
  let prior := effectiveReferences s.store s.contractTtl
  let slot := ContractTtl.slot (.instance ctx.contractId)
  change Extended ctx.time ext (prior slot) (refs slot)
  cases ext with
  | threshold th target =>
    change ContractTtl.extendBoth ctx.ttlContext prior ctx.time ctx.contractId th target = .ok refs at done
    obtain ⟨mid, inst, code⟩ := successfulBind done
    have same := ContractTtl.extend_executable_preserves_instances ctx.ttlContext mid refs
      ctx.time ctx.contractId ctx.contractId (.threshold th target) code
    rw [show refs slot = mid slot from same]
    exact entry_extended (ext := .threshold th target) inst
  | limited target lo hi =>
    change ContractTtl.extendV2 ctx.ttlContext prior ctx.time ctx.contractId .both target lo hi = .ok refs at done
    rw [ContractTtl.extend_v2_both_spec] at done
    cases run : ContractTtl.extendExecutable ctx.ttlContext prior ctx.time ctx.contractId
        (.limited target lo hi) with
    | error => simp [run, Except.bind] at done
    | ok mid =>
      simp only [run, Except.bind] at done
      have same := ContractTtl.extend_executable_preserves_instances ctx.ttlContext prior mid
        ctx.time ctx.contractId ctx.contractId (.limited target lo hi) run
      rw [show prior slot = mid slot from same.symm]
      exact entry_extended done

/-- Successful typed edits leave the instance entry intact. A successful
extension then changes its lifetime according to the same deadline law. -/
theorem edited_deadline {exe : ContractTtl.Executable} {old : UInt32}
    (initial : s.contractTtl (ContractTtl.slot (.instance ctx.contractId)) =
      some ⟨.instance exe, some old⟩)
    (editOk : applyEdit ctx s kc vc key change = .ok t)
    (extended : FrameTtl.step ctx t (request ctx ext) = .ok u) :
    u.contractTtl (ContractTtl.slot (.instance ctx.contractId)) =
      some ⟨.instance exe, some (deadline ctx.time old ext)⟩ := by
  obtain ⟨payload, previous, found, _, updated⟩ := instance_deadline extended
  rw [(edit_effect editOk).2.2, initial] at found
  cases found
  exact updated

/-- A read-only footprint can admit TTL changes and tentative edits. If
persistence then fails, both the edit and TTL extension are rolled back. -/
theorem denied_dirty_flush {exe : ContractTtl.Executable} {old : UInt32}
    (initial : s.contractTtl (ContractTtl.slot (.instance ctx.contractId)) =
      some ⟨.instance exe, some old⟩)
    (editOk : applyEdit ctx s kc vc key change = .ok t)
    (extended : FrameTtl.step ctx t (request ctx ext) = .ok u)
    (denied : ctx.ttlContext.footprint (ContractTtl.slot (.instance ctx.contractId)) ≠
      some .readWrite) :
    StorageFrame.runTx ctx (editAndExtend kc vc key change ext) s =
      (.error (.hostError 3 5), rollbackChild s u) ∧
    (rollbackChild s u).contractTtl = s.contractTtl ∧
    (rollbackChild s u).store = s.store := by
  refine ⟨flush_failure editOk extended ?_, rfl, rfl⟩
  rw [StorageFrame.dirty_access ctx u _ _ (edited_deadline initial editOk extended),
    ite_eq_right denied]

theorem allowed_dirty_flush {exe : ContractTtl.Executable} {old : UInt32}
    (initial : s.contractTtl (ContractTtl.slot (.instance ctx.contractId)) =
      some ⟨.instance exe, some old⟩)
    (editOk : applyEdit ctx s kc vc key change = .ok t)
    (extended : FrameTtl.step ctx t (request ctx ext) = .ok u)
    (allowed : ctx.ttlContext.footprint (ContractTtl.slot (.instance ctx.contractId)) =
      some .readWrite) :
    StorageFrame.runTx ctx (editAndExtend kc vc key change ext) s = (.ok .void, u) ∧
    ledgerGet ctx u .instance kc vc key = .ok change ∧
    u.contractTtl (ContractTtl.slot (.instance ctx.contractId)) =
      some ⟨.instance exe, some (deadline ctx.time old ext)⟩ ∧
    old.toNat ≤ (deadline ctx.time old ext).toNat := by
  have final := edited_deadline initial editOk extended
  have access : StorageFrame.persist ctx u true = .ok () := by
    rw [StorageFrame.dirty_access ctx u _ _ final, ite_eq_left allowed]
  have result := commit_readback editOk extended access
  exact ⟨result.1, result.2.1, final, deadline_mono _ _ _⟩

end SorobanLean.SDK.InstanceTtl
#assert_module_standard_axioms
