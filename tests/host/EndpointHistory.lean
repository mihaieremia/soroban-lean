import SorobanLean.SDK.EndpointHistory

/-! A synthetic caller decodes the lookup key supplied by a child. Failed
conversion selects a fallback key and the next transaction reads the original
cell. A successful child exposes the post-call cell for the selected key. -/
namespace SorobanLean.Tests.EndpointHistory
open SorobanLean.Host Host.LedgerState
open SorobanLean.SDK SDK.Invocation SDK.TypedInvocation SDK.EndpointHistory

inductive Request (κ : Type) where
  | fetch
  | inspect (key : κ)

variable {κ ν δ : Type}

def Output (ν : Type) : Request κ → Type
  | .fetch => κ
  | .inspect _ => Option ν

def script (fallback : κ) : Script (Output (κ := κ) ν) :=
  .send .fetch fun result => .send (.inspect (result.toOption.getD fallback)) fun _ => .done

variable (ctx : Context) (target : Auth.Invocation RuntimeVal)
    (body : Context → Action RuntimeVal) (decode : RuntimeVal → Except δ κ)
    (panic : HostError) (cell : κ → TypedStorage.Cell κ ν)

def dispatch : SDK.EndpointHistory.Dispatch (Output (κ := κ) ν)
  | .fetch => invoke_contract ctx target body decode panic >>= fun key => pure key
  | .inspect key => (cell key).get

variable {s t : State} {raw : RuntimeVal} (fallback : κ) (value : ν)
    (allowed : checkReentry .prohibited s.activeFrames target.contract = .ok ())
    (child : (framed body (ctx.forContract target.contract)).run (pushAuthFrame target s) =
      (.ok raw, t))

include allowed child

theorem decoded {key : κ} (ok : decode raw = .ok key)
    (present : (cell key).read (popAuthFrame t) = .ok (some value)) :
    run (transact (dispatch ctx target body decode panic cell)) (script fallback) s =
      ([⟨.fetch, .ok key⟩, ⟨.inspect key, .ok (some value)⟩], popAuthFrame t) := by
  have first : transact (dispatch ctx target body decode panic cell) .fetch s =
      (.ok key, popAuthFrame t) := strict_resume decode panic (fun k => pure k) allowed child ok
  have second : transact (dispatch ctx target body decode panic cell) (.inspect key) (popAuthFrame t) =
      (.ok (some value), popAuthFrame t) := by
    change runTx (cell key).get _ = _
    rw [runTx, TypedStorage.Cell.get_run, present]
    rfl
  unfold script
  rw [run, first]
  simp only [Except.toOption, Option.getD, run, second]

theorem rejected {cause : δ} (bad : decode raw = .error cause)
    (present : (cell fallback).read s = .ok (some value)) :
    run (transact (dispatch ctx target body decode panic cell)) (script fallback) s =
      ([⟨.fetch, .error panic⟩, ⟨.inspect fallback, .ok (some value)⟩],
        rollbackChild s (popAuthFrame t)) := by
  have first : transact (dispatch ctx target body decode panic cell) .fetch s =
      (.error panic, rollbackChild s (popAuthFrame t)) :=
    strict_bad_result decode panic (fun k => pure k) allowed child bad
  have back := (TypedStorage.read_after_failure (cell fallback)
    (action := dispatch ctx target body decode panic cell .fetch) first).trans present
  have second : transact (dispatch ctx target body decode panic cell) (.inspect fallback)
      (rollbackChild s (popAuthFrame t)) = (.ok (some value), rollbackChild s (popAuthFrame t)) := by
    change runTx (cell fallback).get _ = _
    rw [runTx, TypedStorage.Cell.get_run, back]
    rfl
  unfold script
  rw [run, first]
  simp only [Except.toOption, Option.getD, run, second]

end SorobanLean.Tests.EndpointHistory
#assert_module_standard_axioms
