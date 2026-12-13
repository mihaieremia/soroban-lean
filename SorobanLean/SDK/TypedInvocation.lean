import SorobanLean.SDK.Invocation

/-!
Decoded SDK 30.0.0 Env::invoke_contract and Env::try_invoke_contract
(src/env.rs:469–517, src/error.rs, derive_error_enum_int.rs). Normalize
guest return values inside the child frame per soroban-env-host 30.0.1
src/host/frame.rs:516–565. Convert successful results in the caller.

Assumes a selected entry point with admitted arguments, supplied child
action and pure typed conversions. Caller panic classification is an input.
The projection omits VM fuel, diagnostic reporting and fallible frame
push/pop or instance flushing beyond the decoded LedgerState operations.
-/
namespace SorobanLean.SDK.TypedInvocation
open SorobanLean.Host SorobanLean.Host.LedgerState
open SorobanLean.SDK.Invocation

inductive InvokeError where
  | abort
  | contract (code : UInt32)
  deriving DecidableEq, Repr

variable {α δ ε : Type}

/-- From<Error> for InvokeError in SDK 30. -/
def fromError (err : ScError) : InvokeError :=
  if err.kind = 0 then .contract err.code else .abort

/-- Conversion used by #[contracterror] enums. Retain the original
    discriminant when the caller's enum does not recognize it. -/
def enumError (lookup : UInt32 → Option ε) (err : ScError) : Except InvokeError ε :=
  match fromError err with
  | .abort => .error .abort
  | .contract n => match lookup n with
    | some e => .ok e
    | none => .error (.contract n)

theorem recognized {lookup : UInt32 → Option ε} {n : UInt32} {e : ε}
    (h : lookup n = some e) : enumError lookup ⟨0, n⟩ = .ok e := by
  simp [enumError, fromError, h]

theorem unrecognized {lookup : UInt32 → Option ε} {n : UInt32}
    (h : lookup n = none) : enumError lookup ⟨0, n⟩ = .error (.contract n) := by
  simp [enumError, fromError, h]

theorem noncontract (lookup : UInt32 → Option ε) {kind : UInt32} (code : UInt32)
    (h : kind ≠ 0) : enumError lookup ⟨kind, code⟩ = .error .abort := by
  simp [enumError, fromError, h]

/-- A raw error returned by successful guest execution is a failed
    invocation. A noncontract error becomes Context/InvalidAction. -/
def normalize : Except HostError RuntimeVal → Except HostError RuntimeVal
  | .ok (.error e) =>
    if e.kind = 0 then .error (.contractError e.code) else .error (.hostError 2 6)
  | r => r

def framed (body : Context → Action RuntimeVal) (ctx : Context) : Action RuntimeVal :=
  fun s => let (rv, t) := (body ctx).run s; (normalize rv, t)

/-- The leading Except in Action is reserved for host failures. The
    nested Excepts encode the SDK's Result<Result<T,T::Error>,Result<E,InvokeError>>. -/
abbrev TryResult (α δ ε : Type) := Except (Except InvokeError ε) (Except δ α)

def convert (decode : RuntimeVal → Except δ α) (error : ScError → Except InvokeError ε) :
    RuntimeVal → TryResult α δ ε
  | .error sc => .error (error sc)
  | value => .ok (decode value)

def try_invoke_contract (ctx : Context) (target : Auth.Invocation RuntimeVal)
    (body : Context → Action RuntimeVal) (decode : RuntimeVal → Except δ α)
    (error : ScError → Except InvokeError ε) : Action (TryResult α δ ε) :=
  fun s =>
    let (rv, t) := (tryInvoke ctx target (framed body)).run s
    (rv.map (convert decode error), t)

/-- A strict conversion failure panics in the caller, which can still
    cause an outer transaction or enclosing invocation to roll back. -/
def invoke_contract (ctx : Context) (target : Auth.Invocation RuntimeVal)
    (body : Context → Action RuntimeVal) (decode : RuntimeVal → Except δ α)
    (panic : HostError) : Action α :=
  fun s =>
    let (rv, t) := (invoke ctx target (framed body)).run s
    (rv.bind (fun value => (decode value).mapError (fun _ => panic)), t)

variable {ctx : Context} {target : Auth.Invocation RuntimeVal} {body : Context → Action RuntimeVal}
    {s t : State} {value : RuntimeVal} {err : HostError}
    (decode : RuntimeVal → Except δ α) (error : ScError → Except InvokeError ε)
    (panic : HostError)

theorem try_state (s : State) :
    ((try_invoke_contract ctx target body decode error).run s).2 =
      ((tryInvoke ctx target (framed body)).run s).2 := rfl

theorem strict_state (s : State) :
    ((invoke_contract ctx target body decode panic).run s).2 =
      ((invoke ctx target (framed body)).run s).2 := rfl

theorem try_success
    (ok : (tryInvoke ctx target (framed body)).run s = (.ok value, t))
    (ordinary : ∀ sc, value ≠ .error sc) :
    (try_invoke_contract ctx target body decode error).run s =
      (.ok (.ok (decode value)), t) := by
  unfold ExceptT.run at ok
  simp only [ExceptT.run, try_invoke_contract, ok, Except.map]
  cases value <;> first | rfl | exact False.elim (ordinary _ rfl)

theorem strict_success
    (ok : (invoke ctx target (framed body)).run s = (.ok value, t)) :
    (invoke_contract ctx target body decode panic).run s =
      ((decode value).mapError (fun _ => panic), t) := by
  unfold ExceptT.run at ok
  simp only [ExceptT.run, invoke_contract, ok, Except.bind]

theorem strict_failure
    (failed : (invoke ctx target (framed body)).run s = (.error err, t)) :
    (invoke_contract ctx target body decode panic).run s = (.error err, t) := by
  unfold ExceptT.run at failed
  simp only [ExceptT.run, invoke_contract, failed, Except.bind]

theorem strict_conversion_rollback {cause : δ}
    (ok : (invoke ctx target (framed body)).run s = (.ok value, t))
    (wrong : decode value = .error cause)
    (events : t.events = ⟨s.events.toList ++ tail⟩) :
    ∃ restored, runTx (invoke_contract ctx target body decode panic) s =
      (.error panic, restored) ∧ Rollback s restored := by
  refine ⟨_, ?_, rollback_of_append s t tail events⟩
  rw [runTx, strict_success decode panic ok, wrong]
  rfl

theorem try_recovered {code : ScError}
    (allowed : checkReentry .prohibited s.activeFrames target.contract = .ok ())
    (failed : (framed body (ctx.forContract target.contract)).run (pushAuthFrame target s) =
      (.error err, t))
    (events : t.events = ⟨s.events.toList ++ tail⟩)
    (recover : err.recoveryCode = some code) :
    ∃ restored, (try_invoke_contract ctx target body decode error).run s =
      (.ok (.error (error code)), restored) ∧ Rollback s restored := by
  obtain ⟨restored, h, roll⟩ := tryInvoke_recovered allowed failed events recover
  refine ⟨restored, ?_, roll⟩
  unfold ExceptT.run at h
  simp only [ExceptT.run, try_invoke_contract, h, Except.map, convert]

theorem returned_contract_error {code : UInt32}
    (allowed : checkReentry .prohibited s.activeFrames target.contract = .ok ())
    (returned : (body (ctx.forContract target.contract)).run (pushAuthFrame target s) =
      (.ok (.error ⟨0, code⟩), t))
    (events : t.events = ⟨s.events.toList ++ tail⟩) :
    ∃ restored, (try_invoke_contract ctx target body decode error).run s =
      (.ok (.error (error ⟨0, code⟩)), restored) ∧ Rollback s restored := by
  apply try_recovered decode error allowed _ events (HostError.recoveryCode_contractError code)
  unfold ExceptT.run at returned
  simp [ExceptT.run, framed, returned, normalize]

theorem nonrecoverable
    (allowed : checkReentry .prohibited s.activeFrames target.contract = .ok ())
    (failed : (body (ctx.forContract target.contract)).run (pushAuthFrame target s) =
      (.error err, t))
    (fatal : err.recoveryCode = none) :
    (try_invoke_contract ctx target body decode error).run s =
      (.error err, rollbackChild s t) := by
  have stop : (framed body (ctx.forContract target.contract)).run (pushAuthFrame target s) =
      (.error err, t) := by
    unfold ExceptT.run at failed
    simp only [ExceptT.run, framed, failed, normalize]
  have h := tryCall_nonrecoverable_propagates s target.contract target.function target.args
    (framed body (ctx.forContract target.contract)) err t allowed stop fatal
  change ((tryCall _ _ _ _ _).1.map _, (tryCall _ _ _ _ _).2) = _
  rw [h]
  rfl

theorem returned_noncontract_error {kind code : UInt32}
    (other : kind ≠ 0)
    (allowed : checkReentry .prohibited s.activeFrames target.contract = .ok ())
    (returned : (body (ctx.forContract target.contract)).run (pushAuthFrame target s) =
      (.ok (.error ⟨kind, code⟩), t))
    (events : t.events = ⟨s.events.toList ++ tail⟩) :
    ∃ restored, (try_invoke_contract ctx target body decode error).run s =
      (.ok (.error (error ⟨2, 6⟩)), restored) ∧ Rollback s restored := by
  apply try_recovered decode error allowed _ events HostError.recoveryCode_reentry_prohibited
  unfold ExceptT.run at returned
  simp [ExceptT.run, framed, returned, normalize, other]

/-- A recoverable caller-side type mismatch does not undo a successful
    child's storage or events. Contrast strict_conversion_rollback. -/
theorem try_conversion_failure {cause : δ}
    (allowed : checkReentry .prohibited s.activeFrames target.contract = .ok ())
    (returned : (body (ctx.forContract target.contract)).run (pushAuthFrame target s) =
      (.ok value, t))
    (ordinary : ∀ sc, value ≠ .error sc)
    (wrong : decode value = .error cause) :
    runTx (try_invoke_contract ctx target body decode error) s =
      (.ok (.ok (.error cause)), popAuthFrame t) := by
  have good : normalize (.ok value) = .ok value := by
    cases value <;> first | rfl | exact False.elim (ordinary _ rfl)
  have ok : (tryInvoke ctx target (framed body)).run s = (.ok value, popAuthFrame t) := by
    change tryCall _ _ _ _ _ = _
    unfold ExceptT.run at returned
    simp only [tryCall, call, allowed, ExceptT.run, framed, returned, good]
  rw [runTx, try_success decode error ok ordinary, wrong]

end SorobanLean.SDK.TypedInvocation
#assert_module_standard_axioms
