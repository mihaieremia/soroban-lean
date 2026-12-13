import SorobanLean.SDK.CrossContract

/-! Two synthetic installed executables and a client. The forwarder invokes a
ledger-writing handler and either publishes a receipt or rejects its result.
Registry handlers stand in for the installed code. -/
namespace CrossContractTests
open SorobanLean.Host SorobanLean.Host.LedgerState SorobanLean.Host.Dispatch
open SorobanLean.SDK.StorageCodecs SorobanLean.SDK.CrossContract SorobanLean.SDK.TypedInvocation

def client : Target := ⟨1, "client", []⟩
def writer : Target := ⟨2, "record", [.u32 43]⟩
def forwarder : Target := ⟨3, "forward", []⟩
def ctx : Context :=
  { storage := ⟨1, fun _ => some .readWrite, 119, 199⟩
    ttlContext := ⟨(), fun _ => some .readOnly, 119, 199⟩
    time := ⟨100,1099⟩
    source := 4 }

def ledger : ContractTtl.State := fun slot =>
  match slot.key with
  | .instance id =>
    if id = 2 then some ⟨.instance (.wasm 22), some 900⟩
    else if id = 3 then some ⟨.instance (.wasm 33), some 900⟩
    else none
  | .code hash => if hash = 22 ∨ hash = 33 then some ⟨.wasmCode, some 900⟩ else none
  | _ => none

def initial : State :=
  { store := fun _ => none
    auth := SourceAccountAuth.State.start 4 client []
    contractTtl := ledger
    events := #[] }

def panic := HostError.hostError 1 6
def asCode := enumError (fun code => some code)
def child : Registry := fun exec name =>
  if exec = .wasm 22 ∧ name = "record" then
    some fun c args => do
      let [v] := args | Action.fail (.contractError 1)
      Action.put c .persistent (.u32 7) v
      Action.publish c [] v
      pure v
  else none

def parent (reject : Bool) : Registry := fun exec name =>
  if exec = .wasm 33 ∧ name = "forward" then
    some fun c _ => do
      let n ← strict child c writer ValCodec.u32.decode panic
      Action.publish c [] (.u32 n.toBitVec)
      pure (if reject then .error ⟨0, 17⟩ else .u32 n.toBitVec)
  else none

def slot (s : State) := Storage.valueAt s.store ⟨2, .persistent, .u32 7⟩
def tx (a : Action α) := runTx a.toLedger initial
def success := tx (attempt (parent false) ctx forwarder ValCodec.u32.decode asCode)
def rejected := tx (attempt (parent true) ctx forwarder ValCodec.u32.decode asCode)
def mismatch := tx (attempt (parent false) ctx forwarder ValCodec.bool.decode asCode)
def aborted := tx (strict (parent false) ctx forwarder ValCodec.bool.decode panic)

theorem nested_commit :
    success.1 = .ok (.ok (.ok 43)) ∧ success.2.activeFrames = [client] ∧
    slot success.2 = some (.u32 43) ∧
    Events.Buffer.contractEvents success.2.events =
      [⟨2, [], .u32 43, false, true⟩, ⟨3, [], .u32 43, false, true⟩] :=
  ⟨rfl, rfl, by decide +kernel, rfl⟩

theorem nested_rejection :
    rejected.1 = .ok (.error (.ok 17)) ∧ Rollback initial rejected.2 ∧
    rejected.2.events.toList =
      [⟨2, [], .u32 43, false, false⟩, ⟨3, [], .u32 43, false, false⟩] :=
  ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem conversion :
    mismatch.1 = .ok (.ok (.error HostError.unexpectedType)) ∧
    mismatch.2 = success.2 ∧ aborted.1 = .error panic ∧ Rollback initial aborted.2 :=
  ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem unresolved_is_fatal :
    tx (attempt child ctx forwarder ValCodec.u32.decode asCode) =
      (.error .unsupportedValue, rollbackChild initial initial) := rfl

theorem reserved_is_recoverable :
    tx (attempt child ctx {writer with function := "__constructor"} ValCodec.u32.decode asCode) =
      (.ok (.error (.error .abort)), initial) := rfl

end CrossContractTests
#assert_module_standard_axioms
