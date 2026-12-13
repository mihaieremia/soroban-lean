import SorobanLean.SDK.TypedInvocation

/-! The synthetic caller and callee from typed-invocation/lib.rs. Each runTx
    starts at the caller's entry frame and carries forward the callee store. -/
namespace TypedInvocationTests
open SorobanLean.Host SorobanLean.Host.LedgerState
open SorobanLean.SDK.Invocation SorobanLean.SDK.StorageCodecs SorobanLean.SDK.TypedInvocation

def ctx : Context :=
  { storage := ⟨1, fun _ => some .readWrite, 119, 199⟩
    ttlContext := ⟨(), fun _ => none, 119, 199⟩
    ledgerInfo := some ⟨30,100,1234,Vector.replicate 32 0,1000⟩
    time := ⟨100,1099⟩
    source := 3 }

def initial : State :=
  { store := fun _ => none
    auth := SourceAccountAuth.State.start 3 ⟨1, "caller", []⟩ []
    contractTtl := fun _ => none
    events := #[] }

def target (n : UInt32) : Auth.Invocation RuntimeVal := ⟨2, "child", [.u32 n.toBitVec]⟩

def child (n : UInt32) (c : Context) : Action RuntimeVal := do
  persistentSet c KeyCodec.u32 ValCodec.u32 7 n
  return if n == 17 || n == 23 then .error ⟨0, n⟩ else .u32 n.toBitVec

inductive Known where | declined

def asKnown := enumError (fun n => if n == 17 then some Known.declined else none)

def classify (n : UInt32) : Action (TryResult UInt32 HostError Known) :=
  try_invoke_contract ctx (target n) (child n) ValCodec.u32.decode asKnown

def slot (s : State) := Storage.valueAt s.store ⟨2, .persistent, .u32 7⟩

/-- Instantiation for the synthetic caller. Only propagation and rollback
    are tested for a strict conversion panic, not the VM's panic payload. -/
def panicCode := HostError.hostError 1 6

def direct := runTx (invoke_contract ctx (target 8) (child 8) ValCodec.u32.decode panicCode) initial
def success := runTx (classify 10) direct.2
def known := runTx (classify 17) success.2
def unknown := runTx (classify 23) known.2
def mismatch := runTx
  (try_invoke_contract ctx (target 12) (child 12) ValCodec.bool.decode asKnown) unknown.2
def strict := runTx
  (invoke_contract ctx (target 15) (child 15) ValCodec.bool.decode panicCode) mismatch.2
def reentry := runTx
  (try_invoke_contract ctx ⟨1, "child", [.u32 1]⟩ (child 1) ValCodec.u32.decode asKnown) strict.2

theorem returns :
    direct.1 = .ok 8 ∧
    success.1 = .ok (.ok (.ok 10)) ∧
    known.1 = .ok (.error (.ok .declined)) ∧
    unknown.1 = .ok (.error (.error (.contract 23))) ∧
    mismatch.1 = .ok (.ok (.error HostError.unexpectedType)) ∧
    strict.1 = .error panicCode ∧
    reentry.1 = .ok (.error (.error .abort)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem post_storage :
    slot direct.2 = some (.u32 8) ∧
    slot success.2 = some (.u32 10) ∧
    slot known.2 = some (.u32 10) ∧
    slot unknown.2 = some (.u32 10) ∧
    slot mismatch.2 = some (.u32 12) ∧
    slot strict.2 = some (.u32 12) ∧
    slot reentry.2 = some (.u32 12) := by
  decide +kernel

theorem rollback :
    Rollback success.2 known.2 ∧ Rollback known.2 unknown.2 ∧ Rollback mismatch.2 strict.2 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
   ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
   ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem host_trap :
    let fail := fun _ : Context => (throw (.hostError 7 5) : Action RuntimeVal)
    let out := runTx (try_invoke_contract ctx (target 8) fail ValCodec.u32.decode asKnown) initial
    out.1 = .error (.hostError 7 5) ∧ Rollback initial out.2 :=
  ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end TypedInvocationTests
#assert_module_standard_axioms
