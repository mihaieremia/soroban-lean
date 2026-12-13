import SorobanLean.Host.Invocation
import SorobanLean.Host.SymbolCodec

/-!
Protocol 30 public calls over decoded, restored ledger entries. Resolve each
target afresh, including an external reference and code footprint. A registry
supplies certified source actions by executable and export. Its correspondence
to the installed bytes is an explicit assumption. VM validation, resource
charges, diagnostic logging and internal host calls are outside this model.
-/
namespace SorobanLean.Host.Dispatch

open LedgerState

/-- An action leaves the caller's frame stack in place and may append events.
A failed descendant's marked events are part of the appended suffix. -/
structure Effects (before after : State) : Prop where
  frames : after.activeFrames = before.activeFrames
  log : ∃ tail, after.events = ⟨before.events.toList ++ tail⟩

theorem Effects.refl (s : State) : Effects s s := ⟨rfl, [], by simp⟩

theorem Effects.trans {s t u : State} (a : Effects s t) (b : Effects t u) : Effects s u := by
  obtain ⟨xs, hx⟩ := a.log
  obtain ⟨ys, hy⟩ := b.log
  exact ⟨b.frames.trans a.frames, xs ++ ys, by simp [hy, hx]⟩

structure Action (α : Type) where
  run : State → Except HostError α × State
  effects : ∀ s, Effects s (run s).2

namespace Action

/-- Expose a certified action in the same monad as SDK.Invocation.Action. -/
def toLedger (action : Action α) : ExceptT HostError (StateM State) α := action.run

/-- Existing source/SDK bodies can join a registry after discharging the two
frame and event obligations for all inputs. -/
def ofLedger (body : ExceptT HostError (StateM State) α)
    (effects : ∀ s, Effects s (body.run s).2) : Action α := ⟨body.run, effects⟩

theorem ofLedger_roundtrip (body : ExceptT HostError (StateM State) α)
    (effects : ∀ s, Effects s (body.run s).2) :
    (ofLedger body effects).toLedger = body := rfl

def ret (v : α) : Action α := ⟨fun s => (.ok v, s), Effects.refl⟩

def fail (err : HostError) : Action α := ⟨fun s => (.error err, s), Effects.refl⟩

def bind (a : Action α) (f : α → Action β) : Action β where
  run s := match a.run s with
    | (.error e, t) => (.error e, t)
    | (.ok x, t) => (f x).run t
  effects s := by
    have h := a.effects s
    cases ha : a.run s with
    | mk r t =>
      rw [ha] at h
      cases r with
      | error => exact h
      | ok x => exact h.trans ((f x).effects t)

instance : Monad Action where
  pure := ret
  bind := bind

def publish (ctx : Context) (topics : List RuntimeVal) (value : RuntimeVal) : Action Unit where
  run s := (.ok (), {s with events := Events.record s.events ctx.contractId topics value})
  effects s := ⟨rfl, [⟨ctx.contractId, topics, value, false, true⟩],
    congrArg Array.mk (Events.record_order s.events ctx.contractId topics value)⟩

def read (ctx : Context) (dur : Storage.Durability) (key : RuntimeVal) : Action RuntimeVal where
  run s := ((Storage.getContractData ctx.storage (projectStorage s.contractTtl s.store)
    dur key).mapError HostError.ofStorageError, s)
  effects := Effects.refl

def put (ctx : Context) (dur : Storage.Durability) (key value : RuntimeVal) : Action Unit where
  run s := match putContractData ctx s dur key value with
    | .error e => (.error e, s)
    | .ok t => (.ok (), t)
  effects s := by
    cases h : putContractData ctx s dur key value with
    | error => exact Effects.refl s
    | ok t =>
      obtain ⟨_, _, eq⟩ := successfulBind h
      cases eq
      exact ⟨rfl, [], by simp⟩

end Action

inductive Executable where
  | wasm (hash : ContractTtl.Hash)
  | stellarAsset
  deriving DecidableEq

/-- Returning none means no model. An established missing export is represented
by a handler returning the corresponding VM error. -/
abbrev Registry := Executable → String → Option (Context → List RuntimeVal → Action RuntimeVal)

def resolve (ctx : Context) (s : State) (id : Auth.ContractId) : Except HostError Executable := do
  let ledger := effectiveReferences s.store s.contractTtl
  let instanceEntry ← (ContractTtl.loadInstance ctx.ttlContext ledger id).mapError
    HostError.ofContractTtlError
  let hash ← match instanceEntry with
    | .stellarAsset => pure none
    | .wasm h => pure (some h)
    | .externalRef ref =>
      (ContractTtl.resolveReference ctx.ttlContext ledger ref).mapError
        HostError.ofContractTtlError |>.map some
  let some hash := hash | return .stellarAsset
  let entry ← (Storage.getContractData ctx.ttlContext ledger .persistent (.code hash)).mapError
    HostError.ofStorageError
  match entry with
  | .wasmCode | .wasmBytes _ => return .wasm hash
  | _ => throw (HostError.ofStorageError .storageInternalError)

/-- All three footprint reads are required for an externally referenced
executable. The reference payload is decoded from the owner's storage view. -/
theorem resolve_external (ctx : Context) (s : State) (id : Auth.ContractId)
    (ref : ContractTtl.RefKey) (hash : ContractTtl.Hash)
    (instanceTTL referenceTTL codeTTL : Option UInt32)
    (instanceAccess : Storage.enforce ctx.ttlContext (ContractTtl.slot (.instance id))
      .readOnly = .ok ())
    (referenceAccess : Storage.enforce ctx.ttlContext (ContractTtl.slot (.reference ref))
      .readOnly = .ok ())
    (codeAccess : Storage.enforce ctx.ttlContext (ContractTtl.slot (.code hash))
      .readOnly = .ok ())
    (instanceFound : s.contractTtl (ContractTtl.slot (.instance id)) =
      some ⟨.instance (.externalRef ref), instanceTTL⟩)
    (referenceFound : effectiveReferences s.store s.contractTtl (ContractTtl.slot (.reference ref)) =
      some ⟨.reference (Int256Codec.u256_val_to_be_bytes hash), referenceTTL⟩)
    (codeFound : s.contractTtl (ContractTtl.slot (.code hash)) = some ⟨.wasmCode, codeTTL⟩) :
    resolve ctx s id = .ok (.wasm hash) := by
  let ledger := effectiveReferences s.store s.contractTtl
  have load := ContractTtl.load_instance_present ctx.ttlContext ledger id
    (.externalRef ref) instanceTTL instanceAccess instanceFound
  have resolved := ContractTtl.resolve_reference_found ctx.ttlContext ledger ref
    hash referenceTTL referenceAccess referenceFound
  have code : ledger (ContractTtl.slot (.code hash)) = some ⟨.wasmCode, codeTTL⟩ := codeFound
  unfold ledger at *
  simp [resolve, load, resolved, Storage.getContractData, codeAccess, Storage.valueAt,
    code, Except.mapError, Except.map, Bind.bind, Except.bind, Pure.pure, Except.pure]

abbrev Target := Auth.Invocation RuntimeVal

def prepare (registry : Registry) (ctx : Context) (s : State) (target : Target) :
    Except HostError (Action RuntimeVal) := do
  let _ ← SymbolCodec.encode target.function.toUTF8
  if target.function.toList.take 2 == ['_', '_'] then throw (.hostError 2 6)
  checkReentry .prohibited s.activeFrames target.contract
  let executable ← resolve ctx s target.contract
  let some handler := registry executable target.function | throw .unsupportedValue
  return handler (ctx.forContract target.contract) target.args

/-- A returned error value is a frame failure, before try_call recovery. -/
def exitResult : Except HostError RuntimeVal → Except HostError RuntimeVal
  | .ok (.error e) => if e.kind = 0 then .error (.contractError e.code) else .error (.hostError 2 6)
  | other => other

def finish (s t : State) (result : Except HostError RuntimeVal) :
    Except HostError RuntimeVal × State :=
  match result with
  | .ok val => (.ok val, popAuthFrame t)
  | .error err => (.error err, rollbackChild s t)

def enter (s : State) (target : Target) (body : Action RuntimeVal) :
    Except HostError RuntimeVal × State :=
  let (result, t) := body.run (pushAuthFrame target s)
  finish s t (exitResult result)

/-- Agreement with the existing decoded call once preflight has succeeded. -/
theorem enter_eq_call (s : State) (target : Target) (body : Action RuntimeVal)
    (allowed : checkReentry .prohibited s.activeFrames target.contract = .ok ()) :
    enter s target body =
      LedgerState.call .prohibited target.contract target.function target.args
        (fun start => (exitResult (body.run start).1, (body.run start).2)) s := by
  simp only [LedgerState.call, allowed, ExceptT.run, enter, finish]
  rfl

theorem enter_effects (s : State) (target : Target) (body : Action RuntimeVal) :
    Effects s (enter s target body).2 := by
  let start := pushAuthFrame target s
  let t := (body.run start).2
  obtain ⟨hf, tail, he⟩ := body.effects start
  change t.events = ⟨s.events.toList ++ tail⟩ at he
  change t.activeFrames = (pushAuthFrame target s).activeFrames at hf
  rw [active_push] at hf
  change Effects s (finish s t (exitResult (body.run start).1)).2
  cases exitResult (body.run start).1 with
  | ok val =>
    have pop : (popAuthFrame t).activeFrames = t.activeFrames.drop 1 := by
      cases hs : t.signedAuthorization <;> simp [popAuthFrame, State.activeFrames, hs,
        SignedAuthorization.State.popFrame, SourceAccountAuth.State.popFrame]
    exact ⟨by change (popAuthFrame t).activeFrames = _; rw [pop, hf]; rfl, tail, he⟩
  | error err =>
    refine ⟨?_, tail.map (fun ev => {ev with inSuccessfulCall := false}), ?_⟩
    · change (rollbackChild s t).activeFrames = s.activeFrames
      cases hs : s.signedAuthorization <;> simp [rollbackChild, State.activeFrames, hs,
        SignedAuthorization.State.afterFailedChild, SourceAccountAuth.State.afterFailedChild]
    · change Events.Buffer.rollback t.events s.events.size = _
      rw [he, ← show s.events.toList.length = s.events.size by simp]
      exact congrArg Array.mk (Events.Buffer.rollback_append s.events.toList tail)

def invoke (registry : Registry) (ctx : Context) (target : Target) : Action RuntimeVal where
  run s := match prepare registry ctx s target with
    | .error e => (.error e, s)
    | .ok body => enter s target body
  effects s := by
    cases prepare registry ctx s target with
    | error => exact Effects.refl s
    | ok body => exact enter_effects s target body

def recover : Except HostError RuntimeVal → Except HostError RuntimeVal
  | .ok val => .ok val
  | .error err => match err.recoveryCode with
    | none => .error err
    | some code => .ok (.error code)

def tryInvoke (registry : Registry) (ctx : Context) (target : Target) : Action RuntimeVal where
  run s := let (result, t) := (invoke registry ctx target).run s
           (recover result, t)
  effects := (invoke registry ctx target).effects

/-- Preflight rejection has no effect. Any later failure restores ledger data,
expires pending invoker grants and excludes all descendant events from commit. -/
theorem invoke_failure {registry : Registry} {ctx : Context} {target : Target}
    {s after : State} {err : HostError}
    (failed : (invoke registry ctx target).run s = (.error err, after)) :
    after = s ∨ Rollback s after := by
  simp only [invoke] at failed
  cases h : prepare registry ctx s target with
  | error e => simp [h] at failed; exact .inl failed.2.symm
  | ok body =>
    let start := pushAuthFrame target s
    obtain ⟨tail, he⟩ := (body.effects start).log
    simp only [h, enter, finish] at failed
    split at failed
    · cases failed
    · cases failed
      exact .inr (rollback_of_append s _ tail he)

theorem tryInvoke_same_state (registry : Registry) (ctx : Context) (target : Target) (s : State) :
    ((tryInvoke registry ctx target).run s).2 = ((invoke registry ctx target).run s).2 := rfl

theorem exitResult_ne_error (result : Except HostError RuntimeVal) (code : ScError) :
    exitResult result ≠ .ok (.error code) := by
  cases result with
  | error => simp [exitResult]
  | ok v => cases v <;> simp [exitResult]; split <;> simp

/-- Only recovery can produce an error value at the public try-call boundary.
Consequently every such return has the same ledger guarantees as a failed call. -/
theorem tryInvoke_recovered {registry : Registry} {ctx : Context} {target : Target}
    {s after : State} {code : ScError}
    (recovered : (tryInvoke registry ctx target).run s = (.ok (.error code), after)) :
    ∃ err, (invoke registry ctx target).run s = (.error err, after) ∧
      err.recoveryCode = some code ∧ (after = s ∨ Rollback s after) := by
  change (recover ((invoke registry ctx target).run s).1, ((invoke registry ctx target).run s).2) = _ at recovered
  cases hi : (invoke registry ctx target).run s with
  | mk r t =>
    rw [hi] at recovered
    cases r with
    | error err =>
      cases hc : err.recoveryCode with
      | none => simp [recover, hc] at recovered
      | some sc =>
        simp [recover, hc] at recovered
        obtain ⟨rfl, rfl⟩ := recovered
        exact ⟨err, rfl, hc, invoke_failure hi⟩
    | ok val =>
      simp [recover] at recovered
      obtain ⟨rfl, rfl⟩ := recovered
      simp only [invoke] at hi
      split at hi
      · cases hi
      · simp only [enter, finish] at hi
        split at hi
        · rename_i eq
          cases hi
          exact False.elim (exitResult_ne_error _ code eq)
        · cases hi

end SorobanLean.Host.Dispatch
#assert_module_standard_axioms
