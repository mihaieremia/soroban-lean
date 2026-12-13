import SorobanLean.SDK.EffectfulStorage
import SorobanLean.Host.FrameTtl

/-!
Typed storage operations for the enforcing, restored ledger projection.
The modeled key and value conversions are total on their source domains.
The decoder can fail on a stored value. A failure is an outer HostError,
whereas an absent entry is a successful read of none. Key admission, SDK
codec correspondence, resource accounting and guest ABI remain external.

The store is the current frame's view. Executable reference slots require
reconciliation before reads. Instance writes here describe tentative map
effects only. Their dirty flag and flush belong to Host.StorageFrame.
-/
namespace SorobanLean.SDK.TypedStorage

open SorobanLean.Host SorobanLean.Host.LedgerState
open SorobanLean.SDK.StorageCodecs SorobanLean.SDK.Invocation

structure Cell (κ ν : Type) where
  ctx : Context
  d : Host.Storage.Durability
  kc : KeyCodec κ
  vc : ValCodec ν
  key : κ

/-- On outer failure, both storage views are restored, including deadlines.
Events and authorization are governed by rollbackChild separately. -/
theorem failed_storage {α : Type} {a : Action α} {s t : State} {e : HostError}
    (failed : runTx a s = (.error e, t)) :
    t.store = s.store ∧ t.contractTtl = s.contractTtl := by
  unfold runTx at failed
  split at failed
  · cases failed
  · cases failed; exact ⟨rfl, rfl⟩

namespace Cell

variable {κ ν κ' ν' ε : Type} (c : Cell κ ν)

def slot := c.ctx.storage.slot c.d (c.kc.encode c.key)
def read (s : State) := ledgerGet c.ctx s c.d c.kc c.vc c.key
def present (s : State) := ledgerHas c.ctx s c.d c.kc c.vc c.key

def get : Action (Option ν) := fun s => (c.read s, s)
def has : Action Bool := fun s => (c.present s, s)

def put (v : ν) (s : State) :=
  putContractData c.ctx s c.d (c.kc.encode c.key) (c.vc.encode v)

def delete (s : State) := delContractData c.ctx s c.d (c.kc.encode c.key)

def change (f : State → Except HostError State) : Action Unit :=
  LedgerState.liftExcept fun s => (f s).map ((), ·)

def set (v : ν) : Action Unit := change (c.put v)
def remove : Action Unit := change c.delete

def update (f : Option ν → Action ν) : Action ν :=
  EffectfulStorage.update c.ctx c.d c.kc c.vc c.key f

def tryUpdate (f : Option ν → Action (Except ε ν)) : Action (Except ε ν) :=
  EffectfulStorage.tryUpdate c.ctx c.d c.kc c.vc c.key f

def extend (ext : ContractTtl.Extension) : Action Unit :=
  change fun s => FrameTtl.step c.ctx s (.data c.d (c.kc.encode c.key) ext)

/-- Both persistent and temporary data support this call. Instance TTL
uses the contract path instead. -/
def extendTtl (threshold target : UInt32) : Action Unit :=
  c.extend (.threshold threshold target)

/-- The SDK exposes limited data extensions only for persistent data. -/
def extendTtlWithLimits (_persistent : c.d = .persistent) (target lo hi : UInt32) :
    Action Unit := c.extend (.limited target lo hi)

variable {s t : State} {v : ν} {e : HostError}

theorem get_run (s : State) : c.get.run s = (c.read s, s) := rfl
theorem has_run (s : State) : c.has.run s = (c.present s, s) := rfl

theorem change_success {f : State → Except HostError State} :
    (change f).run s = (.ok (), t) ↔ f s = .ok t := by
  cases h : f s <;> simp [change, ExceptT.run, LedgerState.liftExcept, h, Except.map]
  · intro h'; cases h'
  · constructor <;> intro heq <;> cases heq <;> rfl

theorem change_failure {f : State → Except HostError State} :
    (change f).run s = (.error e, t) ↔ f s = .error e ∧ s = t := by
  cases h : f s <;> simp [change, ExceptT.run, LedgerState.liftExcept, h, Except.map]
  · constructor
    · intro heq; cases heq; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; rfl
  · intro h'; cases h'

theorem set_success : (c.set v).run s = (.ok (), t) ↔ c.put v s = .ok t :=
  change_success

theorem set_failure : (c.set v).run s = (.error e, t) ↔ c.put v s = .error e ∧ s = t :=
  change_failure

theorem remove_success : c.remove.run s = (.ok (), t) ↔ c.delete s = .ok t :=
  change_success

theorem remove_failure : c.remove.run s = (.error e, t) ↔ c.delete s = .error e ∧ s = t :=
  change_failure

theorem set_readback (ok : (c.set v).run s = (.ok (), t)) :
    c.read t = .ok (some v) :=
  (EffectfulStorage.stored_value (kc := c.kc) (vc := c.vc) (c.set_success.mp ok)).1

theorem set_frame (other : Cell κ' ν') (ne : other.slot ≠ c.slot)
    (ok : (c.set v).run s = (.ok (), t)) : other.read t = other.read s :=
  ledgerGet_congr_slot _ _ _ _ _ _ _
    ((EffectfulStorage.stored_value (kc := c.kc) (vc := c.vc) (c.set_success.mp ok)).2.2.1 _ ne)

/-- A delete passes through executable-tag validation as well as the footprint. -/
theorem remove_effect (ok : c.remove.run s = (.ok (), t)) :
    Host.Storage.delContractData c.ctx.storage s.store c.d (c.kc.encode c.key) = .ok t.store ∧
    t = {s with store := t.store} := by
  obtain ⟨store, raw, h⟩ := successfulBind (c.remove_success.mp ok)
  cases h
  obtain ⟨_, _, del⟩ := successfulBind (mapError_eq_ok raw)
  exact ⟨mapError_eq_ok del, rfl⟩

theorem remove_readback (ok : c.remove.run s = (.ok (), t)) :
    c.read t = .ok none := by
  have read := get_after_remove_same c.ctx.storage s.store t.store c.d
    c.kc c.vc c.key (c.remove_effect ok).1
  simp [Cell.read, ledgerGet, read, Except.mapError]

theorem remove_frame (other : Cell κ' ν') (ne : other.slot ≠ c.slot)
    (ok : c.remove.run s = (.ok (), t)) : other.read t = other.read s :=
  ledgerGet_congr_slot _ _ _ _ _ _ _
    ((Host.Storage.del_contract_data_effect _ _ _ _ _ (c.remove_effect ok).1).2 _ ne)

end Cell
end SorobanLean.SDK.TypedStorage
#assert_module_standard_axioms
