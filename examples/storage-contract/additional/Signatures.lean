import StorageContractAeneas
import SorobanLean.ProofAudit
import SorobanLeanAeneas.ConcreteWitness

/- Standalone propositions. The SrblProof module name and explicit binder
   names are significant in v1. The proof file is never imported here. -/
open Aeneas Aeneas.Std Result
open SorobanLean.Host SorobanLeanAeneas

namespace StorageContractProof

private abbrev codec := StorageContractModel.limitCodec
private def announcementTopics : List RuntimeVal := [.symbol "LIMIT".toUTF8]

def runSet (env : EnvState) (value : Std.U32) : Result (Unit × EnvState) := do
  let next ← storage_contract_aeneas.set_limit_core env value
  ok ((), next)

def runGet (env : EnvState) (_ : Unit) : Result (Option Std.U32 × EnvState) := do
  let value ← storage_contract_aeneas.LimitContract.get_limit env
  ok (value, env)

def runAnnouncement (env : EnvState) (input : Address × Std.U32) : Result (Unit × EnvState) := do
  let next ← storage_contract_aeneas.announce_limit_core env input.1 input.2
  ok ((), next)

def limitSlotValue (env : EnvState) : Option RuntimeVal :=
  Storage.valueAt env.state.store (env.ctx.storage.slot .persistent (codec.encodeKey ()))

def LimitTyped (env : EnvState) : Prop :=
  limitSlotValue env = none ∨ ∃ bits : BitVec 32, limitSlotValue env = some (.u32 bits)

inductive LimitCall where
  | get
  | set (value : Std.U32)
  | announce (author : Address) (value : Std.U32)

def runLimitCalls (env : EnvState) : List LimitCall → EnvState
  | [] => env
  | .get :: calls => runLimitCalls (HostBridge.runAtomic runGet env ()).2 calls
  | .set value :: calls => runLimitCalls (HostBridge.runAtomic runSet env value).2 calls
  | .announce author value :: calls => runLimitCalls (HostBridge.runAtomic runAnnouncement env (author, value)).2 calls

-- Retain premise names because v1 hashes include binder names.
set_option linter.unusedVariables false

def empty_limit_is_typed : Prop :=
  ∀ (env : EnvState) (empty : limitSlotValue env = none), LimitTyped env

def get_limit_preserves_type : Prop :=
  ∀ (env : EnvState) (typed : LimitTyped env), LimitTyped (HostBridge.runAtomic runGet env ()).2

def set_limit_preserves_type : Prop :=
  ∀ (env : EnvState) (value : Std.U32) (typed : LimitTyped env),
    LimitTyped (HostBridge.runAtomic runSet env value).2

def announcement_preserves_limit_type : Prop :=
  ∀ (env : EnvState) (author : Address) (value : Std.U32) (typed : LimitTyped env),
    LimitTyped (HostBridge.runAtomic runAnnouncement env (author, value)).2

def limit_type_after_calls : Prop :=
  ∀ (env : EnvState) (calls : List LimitCall) (typed : LimitTyped env),
    LimitTyped (runLimitCalls env calls)

def set_core_can_succeed : Prop :=
  ∀ (env : EnvState) (value : Std.U32)
    (hPerm : ∀ slot, env.ctx.storage.footprint slot = some .readWrite),
    ∃ next, storage_contract_aeneas.set_limit_core env value = ok next

def atomic_set_commits_and_next_reads : Prop :=
  ∀ (env next : EnvState) (value : Std.U32)
    (hCore : storage_contract_aeneas.set_limit_core env value = ok next),
    HostBridge.runAtomic runSet env value = (ok (), next) ∧
    storage_contract_aeneas.LimitContract.get_limit next = ok (some value)

def two_sets_read_each : Prop :=
  ∀ (start middle finish : EnvState) (first second : Std.U32)
    (hFirst : storage_contract_aeneas.set_limit_core start first = ok middle)
    (hSecond : storage_contract_aeneas.set_limit_core middle second = ok finish),
    storage_contract_aeneas.LimitContract.get_limit middle = ok (some first) ∧
    storage_contract_aeneas.LimitContract.get_limit finish = ok (some second)

def set_preserves_other_slot : Prop :=
  ∀ (env next : EnvState) (value : Std.U32) (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (hOther : slot ≠ env.ctx.storage.slot .persistent (codec.encodeKey ()))
    (hCore : storage_contract_aeneas.set_limit_core env value = ok next),
    next.state.store slot = env.state.store slot

def failed_set_rolls_back : Prop :=
  ∀ (env : EnvState) (value : Std.U32) (err : Error)
    (hFail : storage_contract_aeneas.set_limit_core env value = fail err),
    HostBridge.runAtomic runSet env value = (fail err, env)

def denied_announcement_rolls_back : Prop :=
  ∀ (env : EnvState) (author : Address) (value : Std.U32) (err : Error)
    (denied : HostBridge.requireAuth env author = fail err),
    HostBridge.runAtomic runAnnouncement env (author, value) = (fail err, env)

def announcement_appends_exact_event : Prop :=
  ∀ (env next : EnvState) (author : Address) (value : Std.U32)
    (h : storage_contract_aeneas.announce_limit_core env author value = ok next),
    next.state.events.toList = env.state.events.toList ++
      [⟨env.ctx.contractId, announcementTopics, .u32 value.bv, false, true⟩]

end StorageContractProof
