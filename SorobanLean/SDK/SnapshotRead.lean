import SorobanLean.SDK.InstalledHistory

/-! Sufficient, executable conditions for transporting a typed read between
restored snapshots. The caller supplies both snapshots. This does not
simulate archival, restoration, or instance loading. -/
namespace SorobanLean.SDK.PinnedDispatch.History
open SorobanLean.Host SorobanLean.Host.LedgerState TypedStorage

abbrev ReadSlot := Storage.Slot Auth.ContractId RuntimeVal

def readable (s : Snapshot) (k : ReadSlot) : Bool :=
  match Storage.enforce s.ctx.storage k .readOnly with
  | .ok () => true
  | .error _ => false

def currentEntry (s : Snapshot) (k : ReadSlot) : Bool :=
  match k.durability with
  | .instance => (s.state.store k).isSome
  | _ => (Storage.prepareTtl s.ctx.storage s.state.store s.ctx.time k 0).isOk

theorem current_deadline (s : Snapshot) (k : ReadSlot)
    (ledger : k.durability ≠ .instance) (access : readable s k = true)
    (v : RuntimeVal) (ttl : UInt32) (row : s.state.store k = some ⟨v, some ttl⟩) :
    currentEntry s k = true ↔ s.ctx.time.sequence.toNat ≤ ttl.toNat := by
  unfold readable at access
  cases h : Storage.enforce s.ctx.storage k .readOnly with
  | error => simp [h] at access
  | ok u =>
    cases u
    by_cases expired : ttl.toNat < s.ctx.time.sequence.toNat <;>
      cases d : k.durability <;> simp [currentEntry, d, Storage.prepareTtl, h, row, expired, Except.isOk, Except.toBool] <;>
      first | exact False.elim (ledger d) | omega

variable {K V : Type}

/-- Check the specific contract slot, allowing TTL and footprint changes. -/
def carriesRead (c : Cell K V) (pre post : Snapshot) : Bool :=
  let k := pre.ctx.storage.slot c.d (c.kc.encode c.key)
  decide (pre.ctx.contractId = post.ctx.contractId) &&
    decide (pre.ctx.time.sequence.toNat ≤ post.ctx.time.sequence.toNat) &&
    readable pre k && readable post k && currentEntry post k &&
    decide (Storage.valueAt pre.state.store k = Storage.valueAt post.state.store k)

theorem carries_read (c : Cell K V) (pre post : Snapshot)
    (ok : carriesRead c pre post = true) :
    ({c with ctx := post.ctx} : Cell K V).read post.state =
      ({c with ctx := pre.ctx} : Cell K V).read pre.state := by
  simp only [carriesRead, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨id, _⟩, left⟩, right⟩, _⟩, value⟩ := ok
  have slot : post.ctx.storage.slot c.d (c.kc.encode c.key) =
      pre.ctx.storage.slot c.d (c.kc.encode c.key) := by
    unfold Context.contractId at id
    simp [Storage.Context.slot, id]
  have access (s : Snapshot) (k : ReadSlot) (h : readable s k = true) :
      Storage.enforce s.ctx.storage k .readOnly = .ok () := by
    unfold readable at h
    split at h <;> simp_all
  simp only [Cell.read, StorageCodecs.ledgerGet, SDK.Storage.get_spec,
    StorageCodecs.toStorageCodec, slot, access _ _ left, access _ _ right, value]

variable {A : Type}

def checkBoundaries (c : Cell K V) (rs : List (Receipt A V)) : Bool :=
  rs.all fun
    | .boundary pre post => carriesRead c pre post
    | .call _ _ => true

theorem boundaries_read (c : Cell K V) (rs : List (Receipt A V))
    (ok : checkBoundaries c rs = true) (pre post : Snapshot)
    (mem : Receipt.boundary pre post ∈ rs) :
    ({c with ctx := post.ctx} : Cell K V).read post.state =
      ({c with ctx := pre.ctx} : Cell K V).read pre.state := by
  apply carries_read
  unfold checkBoundaries at ok
  exact List.all_eq_true.mp ok _ mem

end SorobanLean.SDK.PinnedDispatch.History
#assert_module_standard_axioms
