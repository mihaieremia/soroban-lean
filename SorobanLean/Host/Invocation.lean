import SorobanLean.Host.LedgerState
import SorobanLean.ProofAudit

/-!
Protocol 30 model at the decoded call boundary. An invocation changes the
current contract, retaining ledger metadata and the transaction footprint.
The existing ledger operations assume restored storage and sufficient budget.
These laws concern that model, not an implementation of the VM or dispatch.
-/

namespace SorobanLean.Host.LedgerState

def Context.forContract (ctx : Context) (id : Auth.ContractId) : Context :=
  {ctx with storage.currentContract := id}

theorem Context.Consistent.forContract {ctx : Context} (ok : ctx.Consistent)
    (id : Auth.ContractId) : (ctx.forContract id).Consistent := ok

theorem Context.slot_separation (ctx : Context) (id : Auth.ContractId)
    (distinct : ctx.contractId ≠ id) (dur dur' : Storage.Durability) (key key' : RuntimeVal) :
    ctx.storage.slot dur key ≠ (ctx.forContract id).storage.slot dur' key' :=
  fun eq => distinct (congrArg Storage.Slot.contract eq)

theorem active_push (state : State) (target : Auth.Invocation RuntimeVal) :
    (pushAuthFrame target state).activeFrames = target :: state.activeFrames := by
  cases h : state.signedAuthorization <;>
    simp [State.activeFrames, pushAuthFrame, SourceAccountAuth.State.pushFrame,
      SignedAuthorization.State.pushFrame, h]

/-- Failed calls keep diagnostic events and expire pending invoker grants.
    The committed projection includes only successful contract events. -/
structure Rollback (before after : State) : Prop where
  store : after.store = before.store
  contractTtl : after.contractTtl = before.contractTtl
  classic : after.classic = before.classic
  delegatedAuth : after.delegatedAuth = before.delegatedAuth
  auth : after.auth = before.auth.afterFailedChild
  signedAuthorization : after.signedAuthorization =
    before.signedAuthorization.map SignedAuthorization.State.afterFailedChild
  committed : Events.Buffer.contractEvents after.events = Events.Buffer.contractEvents before.events

theorem rollback_of_append (before failed : State) (tail : List Events.ContractEvent)
    (h : failed.events = ⟨before.events.toList ++ tail⟩) :
    Rollback before (rollbackChild before failed) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp only [rollbackChild, h]
  rw [← show before.events.toList.length = before.events.size by simp]
  exact Events.Buffer.contractEvents_rollback_append before.events.toList tail

/-- A direct contract invoker authorizes the child without spending a
    separate invocation-tree node in the source-account branch. -/
theorem authorize_direct_parent (ctx : Context) (state : State)
    (parent child : Auth.Invocation RuntimeVal) (rest : List (Auth.Invocation RuntimeVal))
    (unsigned : state.signedAuthorization = none)
    (active : state.auth.frames = parent :: rest) (contract : parent.isContractCall = true) :
    authorizeAddress (ctx.forContract child.contract) (pushAuthFrame child state)
      (.contract parent.contract) = .ok (pushAuthFrame child state) := by
  simp [authorizeAddress, pushAuthFrame, unsigned, SourceAccountAuth.State.pushFrame,
    SourceAccountAuth.authorizeContract, InvokerAuth.tryAuthorize, active, contract,
    Except.mapError, Except.map]

end SorobanLean.Host.LedgerState
#assert_module_standard_axioms
