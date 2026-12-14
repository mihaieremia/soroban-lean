"""Generate an inductive replay theorem for compatible loaded-map writers and a guest reader."""
from .map_builder_transition import binders
from .storage_transition import identifier


def generate(reader, writers, arg_codec, ret_codec):
    loaded = [(i, w) for i, w in enumerate(writers)
              if w["format"] == "srbl-map-builder-v1" and "loaded" in w]
    if not loaded:
        return [], ""
    record = "T_" + identifier(reader["record"].split("::")[-1])
    requests, results, steps, advance, proofs = [], [], [], [], []
    for i, writer in loaded:
        args, inputs = binders(writer)
        pairs = f"Chain{i}.pairs {inputs}"
        requests.append(f"  | write{i} {args}")
        results.append(f"  | rejected{i} (error : Chain{i}.Failure)")
        steps.append(f"""  | .write{i} {inputs}, s =>
    match Chain{i}.prepare ctx s ({pairs}) with
    | .error e => (.ok (.rejected{i} e), s)
    | .ok entries =>
      match runTx ((Chain{i}.target ctx).set entries) s with
      | (.error e, t) => (.error e, t)
      | (.ok (), t) => (.ok .committed, t)""")
        advance.append(f"""  | .write{i} {inputs}, .ok .committed =>
    fun owner => StoredMap.lookupAfter owner ({pairs}) (view owner)""")
        proofs.append(f"""  | write{i} {inputs} =>
    simp only [step]
    cases prepared : Chain{i}.prepare ctx s ({pairs}) with
    | error =>
      exact ⟨trivial, before, load, ord, rows⟩
    | ok entries =>
      simp only
      cases saved : runTx ((Chain{i}.target ctx).set entries) s with
      | mk result t =>
        cases result with
        | error e =>
          exact ⟨trivial, before, (Chain{i}.failed_save ctx s t entries e saved).trans load, ord, rows⟩
        | ok u =>
          cases u
          obtain ⟨readback, selected, _⟩ :=
            Chain{i}.raw_post {inputs} ctx s t before entries load ord prepared saved
          change (Chain{i}.target ctx).read s = .ok (some before) at load
          have applied : StoredMap.populate Chain{i}.schema before ({pairs}) = .ok entries := by
            simp only [Chain{i}.prepare, load] at prepared
            cases eff : StoredMap.populate Chain{i}.schema before ({pairs}) with
            | error => simp [eff, Except.mapError] at prepared
            | ok m =>
              simp [eff, Except.mapError] at prepared
              rw [prepared]
          refine ⟨trivial, entries, readback, ordered _ _ ord applied, ?_⟩
          intro owner
          change lookup entries owner = StoredMap.lookupAfter owner ({pairs}) (view owner)
          rw [← rows owner]
          exact selected owner""")
    source = f"""
namespace WriterHistory
open SorobanLean.SDK.EndpointHistory

inductive Request where
  | read (frame : GuestAbi.Frame) (word : Value.Word)
{chr(10).join(requests)}

inductive Observation where
  | observed (outcome : GuestRead.Outcome)
  | committed
{chr(10).join(results)}

abbrev Out (_ : Request) := Observation
abbrev View := StellarAsset.Address → Map.Result Empty (Option {record})

def step (ctx : Context) : Step Out State
  | .read frame word, s => (.ok (.observed (invokeRead ctx s frame word)), s)
{chr(10).join(steps)}

def advance (view : View) : (r : Request) → Result Out r → View
{chr(10).join(advance)}
  | _, _ => view

def agrees (view : View) : (r : Request) → Result Out r → Prop
  | .read frame word, result =>
    result = .ok (.observed (GuestRead.invoke {arg_codec} {ret_codec}
      (fun owner => .ok (view owner)) frame word))
  | _, _ => True

def holds (ctx : Context) (s : State) (view : View) : Prop :=
  ∃ entries, (outerAccounts ctx).read s = .ok (some entries) ∧ CollectionAbi.Ordered entries ∧
    ∀ owner, lookup entries owner = view owner

private theorem ordered (schema : StoredMap.Schema StellarAsset.Address {record})
    (pairs : List (StellarAsset.Address × {record})) {{m n : CollectionAbi.Entries}}
    (ord : CollectionAbi.Ordered m) (ok : StoredMap.populate schema m pairs = .ok n) :
    CollectionAbi.Ordered n := by
  induction pairs generalizing m with
  | nil => cases ok; exact ord
  | cons p tail ih =>
    obtain ⟨k, x⟩ := p
    cases set : Map.set StoredMap.cmp m (schema.key.encode k) (schema.value.encode x) with
    | error => simp [StoredMap.populate, set, Bind.bind, Except.bind] at ok
    | ok next =>
      simp only [StoredMap.populate, set, Bind.bind, Except.bind] at ok
      exact ih (Map.set_ordered Map.runtimeComparisonLaws set) ok

theorem step_sound (ctx : Context) (r : Request) (s : State) (view : View)
    (initial : holds ctx s view) :
    agrees view r (step ctx r s).1 ∧ holds ctx (step ctx r s).2 (advance view r (step ctx r s).1) := by
  obtain ⟨before, load, ord, rows⟩ := initial
  cases r with
  | read frame word =>
    have same : readLedger ctx s = fun owner => .ok (view owner) := by
      funext owner
      simp only [readLedger, load, rows]
    refine ⟨?_, before, load, ord, rows⟩
    simp only [step, agrees, invokeRead, same]
{chr(10).join(proofs)}

def replay (view : View) : List (Receipt Out) → View
  | [] => view
  | ⟨r, result⟩ :: rest => replay (advance view r result) rest

def readsAgree (view : View) : List (Receipt Out) → Prop
  | [] => True
  | ⟨r, result⟩ :: rest => agrees view r result ∧ readsAgree (advance view r result) rest

theorem history_sound (ctx : Context) (script : Script Out) (s : State) (view : View)
    (initial : holds ctx s view) :
    let (log, last) := run (step ctx) script s
    readsAgree view log ∧ holds ctx last (replay view log) := by
  induction script generalizing s view with
  | done => exact ⟨trivial, initial⟩
  | send r next ih =>
    obtain ⟨checked, post⟩ := step_sound ctx r s view initial
    have tail := ih (step ctx r s).1 (step ctx r s).2 _ post
    exact ⟨⟨checked, tail.1⟩, tail.2⟩

end WriterHistory
"""
    return ["WriterHistory.step_sound", "WriterHistory.history_sound"], source
