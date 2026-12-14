import SorobanLean.Host.Dispatch
import SorobanLean.Host.Sha256
import SorobanLean.Host.Endian
import SorobanLean.SDK.KeyedHistory
import SorobanLean.SDK.TypedStorageLaws

/-! Local verification admission at the restored-ledger boundary. The digest
is supplied by the compiler receipt. This does not certify VM execution. -/
namespace SorobanLean.SDK.PinnedDispatch
open SorobanLean.Host SorobanLean.Host.LedgerState TypedStorage TypedStorage.KeyedHistory

def codeHash (bytes : ByteArray) : ContractTtl.Hash :=
  BitVec.ofNat 256 (Endian.readBE (Sha256.digest bytes))

def installed (ctx : Context) (s : State) (id : Auth.ContractId) (pin : ContractTtl.Hash) : Bool :=
  match Dispatch.resolve ctx s id with
  | .ok (.wasm h) =>
    match s.contractTtl (ContractTtl.slot (.code h)) with
    | some ⟨.wasmBytes bytes, _⟩ => decide (h = pin ∧ codeHash bytes = pin)
    | _ => false
  | _ => false

theorem installed_iff (ctx : Context) (s : State) (id : Auth.ContractId) (pin : ContractTtl.Hash) :
    installed ctx s id pin = true ↔
      Dispatch.resolve ctx s id = .ok (.wasm pin) ∧
      ∃ bytes ttl, s.contractTtl (ContractTtl.slot (.code pin)) = some ⟨.wasmBytes bytes, ttl⟩ ∧
        codeHash bytes = pin := by
  constructor
  · intro ok
    unfold installed at ok
    split at ok
    · rename_i h resolved
      split at ok
      · rename_i bytes ttl found
        obtain ⟨rfl, digest⟩ := of_decide_eq_true ok
        exact ⟨resolved, bytes, ttl, found, digest⟩
      · contradiction
    · contradiction
  · rintro ⟨resolved, bytes, ttl, found, digest⟩
    simp [installed, resolved, found, digest]

variable {K V : Type} (c : Cell K V) (x : Edit K V)

theorem edit_effects (s : State) : Dispatch.Effects s ((applyEdit c x).run s).2 := by
  let cell := {c with key := x.key}
  unfold applyEdit
  cases h : x.value with
  | some v =>
    change Dispatch.Effects s ((cell.set v).run s).2
    rw [Cell.set, Cell.change_run]
    cases put : cell.put v s with
    | error => exact Dispatch.Effects.refl s
    | ok t =>
      obtain ⟨_, _, eq⟩ := successfulBind put
      cases eq
      exact ⟨rfl, [], by simp⟩
  | none =>
    change Dispatch.Effects s (cell.remove.run s).2
    cases run : cell.remove.run s with
    | mk r t =>
      cases r with
      | error =>
        rw [← (cell.remove_failure.mp run).2]
        exact Dispatch.Effects.refl s
      | ok =>
        have same := (cell.remove_effect run).2
        exact show Dispatch.Effects s t from by
          conv => rhs; rw [same]
          exact ⟨rfl, [], by simp⟩

def body : Dispatch.Action RuntimeVal :=
  (Dispatch.Action.ofLedger (applyEdit c x) (edit_effects c x)).bind fun _ => .ret .void

theorem enter_edit (s : State) (target : Dispatch.Target)
    (allowed : checkReentry .prohibited s.activeFrames target.contract = .ok ()) :
    Dispatch.enter s target (body c x) =
      call .prohibited target.contract target.function target.args
        (do applyEdit c x; pure RuntimeVal.void) s := by
  rw [Dispatch.enter_eq_call _ _ _ allowed]
  congr 1
  funext start
  change _ = (do applyEdit c x; pure RuntimeVal.void : Invocation.Action RuntimeVal).run start
  simp only [body, Dispatch.Action.bind, Dispatch.Action.ofLedger, ExceptT.run_bind]
  simp only [bind, StateT.bind]
  cases h : (applyEdit c x).run start with
  | mk r t => cases r <;> rfl

variable {A : Type} (pin : ContractTtl.Hash)
    (decode : Auth.ContractId → Dispatch.Target → Option A)
    (handler : Context → A → Dispatch.Action RuntimeVal)

def registry : Dispatch.Registry := fun executable name =>
  if executable = .wasm pin then
    some fun ctx args =>
      match decode ctx.contractId ⟨ctx.contractId, name, args⟩ with
      | none => .fail .unsupportedValue
      | some a => handler ctx a
  else none

theorem prepared (ctx : Context) (s : State) (target : Dispatch.Target) (a : A)
    (pinned : installed ctx s target.contract pin = true)
    (matched : decode target.contract target = some a)
    (symbol : ∃ repr, SymbolCodec.encode target.function.toUTF8 = .ok repr)
    (publicName : (target.function.toList.take 2 == ['_', '_']) = false)
    (allowed : checkReentry .prohibited s.activeFrames target.contract = .ok ()) :
    Dispatch.prepare (registry pin decode handler) ctx s target =
      .ok (handler (ctx.forContract target.contract) a) := by
  obtain ⟨repr, encoded⟩ := symbol
  simp only [String.toUTF8_eq_toByteArray] at encoded
  have resolved := ((installed_iff _ _ _ _).mp pinned).1
  have decoded : decode (ctx.forContract target.contract).contractId
      ⟨(ctx.forContract target.contract).contractId, target.function, target.args⟩ = some a := matched
  simp [Dispatch.prepare, registry, encoded, publicName, allowed, resolved, decoded,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

def invokeTx (reg : Dispatch.Registry) (ctx : Context) (target : Dispatch.Target)
    (recover : Bool) (s : State) :=
  runTx (if recover then (Dispatch.tryInvoke reg ctx target).toLedger
    else (Dispatch.invoke reg ctx target).toLedger) s

theorem invoke_edit (reg : Dispatch.Registry) (ctx : Context) (target : Dispatch.Target)
    (recover : Bool) (s : State)
    (ready : Dispatch.prepare reg ctx s target = .ok (body c x))
    (allowed : checkReentry .prohibited s.activeFrames target.contract = .ok ()) :
    invokeTx reg ctx target recover s =
      runTx (if recover then
        fun t => tryCall target.contract target.function target.args
          (do applyEdit c x; pure RuntimeVal.void) t
      else fun t => call .prohibited target.contract target.function target.args
          (do applyEdit c x; pure RuntimeVal.void) t) s := by
  cases recover <;>
    simp only [invokeTx, Bool.false_eq_true, ite_false, ite_true, runTx, Dispatch.Action.toLedger,
      ExceptT.run, Dispatch.invoke, Dispatch.tryInvoke, ready, enter_edit c x s target allowed, tryCall]
  cases call .prohibited target.contract target.function target.args
      (do applyEdit c x; pure RuntimeVal.void) s with
  | mk r t =>
    cases r with
    | ok => rfl
    | error e => cases h : e.recoveryCode <;> simp [Dispatch.recover, h]

end SorobanLean.SDK.PinnedDispatch
#assert_module_standard_axioms
