"""Bind the decoded writer registry to the exact Wasm digest in the compiler schema."""
import re
from .storage_transition import require


def generate(schema, params, args):
    pin = schema.get("wasm_sha256")
    require(isinstance(pin, str) and re.fullmatch("[0-9a-f]{64}", pin), "missing or invalid writer Wasm digest")
    return f"""
open SorobanLean.SDK.PinnedDispatch

def artifactHash : ContractTtl.Hash := 0x{pin}

def writerRegistry {params} : Dispatch.Registry :=
  registry artifactHash resolve (fun child a => body (target child{args}) (edit child{args} a))

def runInstalled (ctx : Context){params} (targetCall : Dispatch.Target) (recover : Bool) (s : State) :
    Option Response × State :=
  if installed ctx s targetCall.contract artifactHash then
    match resolve targetCall.contract targetCall with
    | none => (none, s)
    | some _ =>
      let (r, t) := invokeTx (writerRegistry{args}) ctx targetCall recover s
      (some r, t)
  else (none, s)

theorem installed_identity (ctx : Context){params} (targetCall : Dispatch.Target)
    (recover : Bool) (s : State) (r : Response) (t : State)
    (ran : runInstalled ctx{args} targetCall recover s = (some r, t)) :
    Dispatch.resolve ctx s targetCall.contract = .ok (.wasm artifactHash) ∧
    (∃ bytes ttl, s.contractTtl (ContractTtl.slot (.code artifactHash)) =
      some ⟨.wasmBytes bytes, ttl⟩ ∧ codeHash bytes = artifactHash) ∧
    ∃ a, encodeCall targetCall.contract a = targetCall := by
  unfold runInstalled at ran
  split at ran
  · rename_i pinned
    obtain ⟨resolved, bytes⟩ := (installed_iff _ _ _ _).mp pinned
    split at ran
    · cases ran
    · rename_i a matched
      exact ⟨resolved, bytes, a, (dispatch_exact _ _ _).mp matched⟩
  · cases ran

theorem installed_rejected (ctx : Context){params} (targetCall : Dispatch.Target)
    (recover : Bool) (s : State)
    (missing : installed ctx s targetCall.contract artifactHash = false ∨
      resolve targetCall.contract targetCall = none) :
    runInstalled ctx{args} targetCall recover s = (none, s) := by
  rcases missing with bad | bad <;> simp [runInstalled, bad]

theorem installed_bound (ctx : Context){params} (targetCall : Dispatch.Target)
    (recover : Bool) (s : State) (a : Call)
    (pinned : installed ctx s targetCall.contract artifactHash = true)
    (matched : resolve targetCall.contract targetCall = some a)
    (symbol : ∃ repr, SymbolCodec.encode targetCall.function.toUTF8 = .ok repr)
    (publicName : (targetCall.function.toList.take 2 == ['_', '_']) = false)
    (allowed : checkReentry .prohibited s.activeFrames targetCall.contract = .ok ()) :
    runInstalled ctx{args} targetCall recover s =
      runResolved ctx targetCall.contract targetCall recover s := by
  have ready := prepared artifactHash resolve
    (fun child a => body (target child{args}) (edit child{args} a))
    ctx s targetCall a pinned matched symbol publicName allowed
  simp only [runInstalled, pinned, ite_true, matched, runResolved, writerRegistry,
    invoke_edit _ _ _ _ _ recover s ready allowed]
  cases a <;> cases recover <;> rfl

theorem installed_frame (ctx : Context){params} (targetCall : Dispatch.Target)
    (recover : Bool) (s : State) (apart : ctx.storage.currentContract ≠ targetCall.contract)
    (symbol : ∃ repr, SymbolCodec.encode targetCall.function.toUTF8 = .ok repr)
    (publicName : (targetCall.function.toList.take 2 == ['_', '_']) = false)
    (allowed : checkReentry .prohibited s.activeFrames targetCall.contract = .ok ()) :
    (runInstalled ctx{args} targetCall recover s).2.store (target ctx{args}).slot =
      s.store (target ctx{args}).slot := by
  cases h : installed ctx s targetCall.contract artifactHash with
  | false => rw [installed_rejected ctx{args} targetCall recover s (.inl h)]
  | true =>
    cases m : resolve targetCall.contract targetCall with
    | none => rw [installed_rejected ctx{args} targetCall recover s (.inr m)]
    | some a =>
      rw [installed_bound ctx{args} targetCall recover s a h m symbol publicName allowed]
      exact dispatch_frame ctx{args} targetCall.contract targetCall recover s apart

theorem installed_no_effect (ctx : Context){params} (targetCall : Dispatch.Target)
    (recover : Bool) (s t : State)
    (reject : runInstalled ctx{args} targetCall recover s = (none, t)) : t = s := by
  unfold runInstalled at reject
  split at reject
  · split at reject <;> cases reject
    rfl
  · cases reject
    rfl

theorem installed_separation (ctx : Context){params} (targetCall : Dispatch.Target)
    (recover : Bool) (s : State) (apart : ctx.storage.currentContract ≠ targetCall.contract) :
    (runInstalled ctx{args} targetCall recover s).2.store (target ctx{args}).slot =
      s.store (target ctx{args}).slot := by
  cases h : Dispatch.prepare (writerRegistry{args}) ctx s targetCall with
  | ok b =>
    obtain ⟨symbol, publicName, allowed⟩ :=
      SorobanLean.SDK.PinnedDispatch.History.preflight_ready _ _ _ _ _ h
    exact installed_frame ctx{args} targetCall recover s apart symbol publicName allowed
  | error e =>
    have same := SorobanLean.SDK.PinnedDispatch.History.preflight_frame
      (writerRegistry{args}) ctx targetCall recover s ⟨e, h⟩
    unfold runInstalled
    split
    · split
      · rfl
      · exact congrFun same _
    · rfl

open SorobanLean.SDK.PinnedDispatch.History

def installedStep {params} :=
  runStep artifactHash action (fun ctx => operation ctx{args}) (fun ctx => runInstalled ctx{args})

def installedSpec {params} :=
  spec artifactHash (fun ctx => target ctx{args}) action (fun ctx => runInstalled ctx{args})
    (fun ctx => edit ctx{args}) (fun i => ∃ a, encodeCall i.contract a = i)

theorem installed_history {params}
    (xs : SorobanLean.SDK.PinnedDispatch.History.Script Call _) (s : Snapshot) :
    let (rs, t) := SorobanLean.SDK.PinnedDispatch.History.execute (installedStep{args}) xs s
    Checked (installedSpec{args}) s rs t := by
  apply verify_installed artifactHash (fun ctx => target ctx{args}) action (fun ctx => operation ctx{args})
    (fun ctx => runInstalled ctx{args}) (fun ctx => edit ctx{args}) (fun i => ∃ a, encodeCall i.contract a = i)
    (fun ctx => binding ctx{args}) (fun _ => rfl)
  · intro ctx i recover pre r post ran
    obtain ⟨resolved, bytes, valid⟩ := installed_identity ctx{args} i recover pre r post ran
    exact ⟨⟨resolved, bytes⟩, valid⟩
  · exact fun ctx => installed_no_effect ctx{args}
  · exact fun ctx => installed_separation ctx{args}
"""
