"""Compose decoded direct storage calls from one compiler subject."""
from . import keyed_dispatch, pinned_dispatch, storage_operations as ops
from .storage_transition import require


def matches(writer, reader):
    return (writer["format"] == reader["format"] == "srbl-storage-operation-v1"
            and reader["operation"] == "get" and writer["operation"] in ("set", "remove")
            and writer["durability"] == reader["durability"]
            and tuple(writer["key"]) == tuple(reader["key"])
            and (writer["operation"] == "remove" or writer["value_type"] == reader["value_type"]))


def generate(reader, writers, schema, codecs):
    constructors, actions, edits, bodies = [], [], [], []
    for i, writer in enumerate(writers):
        require(matches(writer, reader), "incompatible keyed history")
        generated, _, _, _ = ops.plan(writer, schema, codecs)
        body = generated.split("namespace RecordProof.Ledger", 1)[1].split("end RecordProof.Ledger", 1)[0]
        bodies.append(f"namespace Writer{i}\n{body}\nend Writer{i}")
        params, args = ops.parameters(writer)
        constructors.append(f"  | call{i}{params}")
        pattern = f"  | .call{i}{args} => "
        actions.append(pattern + f"Writer{i}.operation ctx{args}")
        value = "some " + ops.record_values.render(writer) if writer["operation"] == "set" else "none"
        edits.append(pattern + f"⟨(Writer{i}.target ctx{args}).key, {value}⟩")
    params, args = ops.parameters(reader)
    query = "target ctx" + args
    output = codecs["abi_codecs"][reader["endpoint"].split("::")[-1] + "::output:0"]
    names = ["History." + n for n in ("binding", "read_history", "return_history", "disjoint", "preserves", "adaptive_calls", "foreign_edits",
                        "dispatch_roundtrip", "dispatch_exact", "dispatch_rejected", "dispatch_bound", "dispatch_frame", "dispatch_history",
                        "installed_identity", "installed_rejected", "installed_bound", "installed_frame",
                        "installed_no_effect", "installed_separation", "installed_history")]
    names.extend(f"History.Writer{i}.arithmetic_exact_{j}" for i, w in enumerate(writers)
                 for j, _ in ops.checked_fields(w))
    laws = f"""
namespace History
open KeyedHistory SorobanLean.SDK.Invocation

{chr(10).join(bodies)}

inductive Call where
{chr(10).join(constructors)}

def action (ctx : Context) : Call → Action Unit
{chr(10).join(actions)}

def edit (ctx : Context){params} :=
  let c := {query}
  let typed {{K V : Type}} (_ : Cell K V) (x : Call → Edit K V) := x
  typed c fun
{chr(10).join(edits)}

theorem binding (ctx : Context){params} (a : Call) :
    action ctx a = applyEdit ({query}) (edit ctx{args} a) := by
  cases a <;> rfl

def expected (ctx : Context){params} (s : State) (xs : List Call) (rs : List Outcome) :=
  (xs.zip rs).foldl (fun old ar => predict ({query}) (edit ctx{args} ar.1) ar.2 old)
    (({query}).read s)

theorem read_history (ctx : Context){params} (s t : State) (xs : List Call) (rs : List Outcome)
    (run : execute (action ctx) xs s = (rs, t)) :
    rs.length = xs.length ∧
    (operation ctx{args}).run t = (expected ctx{args} s xs rs, t) := by
  have evidence := history ({query}) (action ctx) (edit ctx{args}) (binding ctx{args}) xs s
  rw [run] at evidence
  exact ⟨evidence.1, congrArg (fun r => (r, t)) evidence.2⟩

theorem disjoint (ctx : Context){params} (s : State) (xs : List Call)
    (apart : ∀ a ∈ xs, ({query}).key ≠ (edit ctx{args} a).key) :
    (operation ctx{args}).run (execute (action ctx) xs s).2 =
      (({query}).read s, (execute (action ctx) xs s).2) := by
  rw [operation, Cell.get_run,
    disjoint_history ({query}) (action ctx) (edit ctx{args}) (binding ctx{args}) xs s apart]

theorem preserves (ctx : Context){params} (s : State) (xs : List Call)
    (P : Except HostError (Domain {output}) → Prop)
    (initial : P (({query}).read s))
    (checked : ∀ a ∈ xs, ∀ pre post, runTx (action ctx a) pre = (.ok (), post) →
      ({query}).key = (edit ctx{args} a).key → P (.ok (edit ctx{args} a).value)) :
    P ((operation ctx{args}).run (execute (action ctx) xs s).2).1 :=
  preserve_read ({query}) (action ctx) (edit ctx{args}) P (binding ctx{args}) xs s initial checked

theorem return_history (ctx : Context){params} (s t : State) (xs : List Call) (rs : List Outcome)
    (run : execute (action ctx) xs s = (rs, t))
    (v : Domain {output}) (ok : expected ctx{args} s xs rs = .ok v)
    (f g : GuestAbi.Frame) (w : Value.Word)
    (out : GuestAbi.encode f ({output}.encode v) = .ok (w, g)) :
    exportResult ctx{args} t f = .ok (w, g) ∧ {output}.fromGuest g w = .ok v ∧ GuestAbi.Extends f g := by
  apply get_return ctx{args} t t v _ f g w out
  unfold runTx
  rw [(read_history ctx{args} s t xs rs run).2, ok]

open KeyedHistory.Interleave

theorem adaptive_calls {{X : Type}} (ctx : Context){params} (dispatch : X → External)
    (frames : ∀ x, Framed ({query}) (dispatch x))
    (xs : Script Call X _) (s : State) :
    let (rs, t) := executeScript ({query}) (action ctx) dispatch (operation ctx{args}) xs s
    agrees ({query}) (edit ctx{args}) rs (({query}).read s) (({query}).read t) :=
  adaptive ({query}) (action ctx) dispatch (operation ctx{args}) (edit ctx{args})
    (binding ctx{args}) rfl frames xs s

def foreign (ctx : Context){params} (x : Auth.Invocation RuntimeVal × Bool × Call) :=
  foreignEdit x.1 x.2.1 ({query}) (edit ctx{args} x.2.2)

theorem foreign_edits (ctx : Context){params}
    (xs : Script Call ({{i : Auth.Invocation RuntimeVal // ctx.storage.currentContract ≠ i.contract}} × Bool × Call) _)
    (s : State) :
    let dispatch := fun x : ({{i : Auth.Invocation RuntimeVal // ctx.storage.currentContract ≠ i.contract}} × Bool × Call) =>
      foreign ctx{args} (x.1.val, x.2)
    let (rs, t) := executeScript ({query}) (action ctx) dispatch (operation ctx{args}) xs s
    agrees ({query}) (edit ctx{args}) rs (({query}).read s) (({query}).read t) := by
  apply adaptive_calls
  intro x
  exact foreign_frame ({query}) x.1.val x.2.1 ({query}) (edit ctx{args} x.2.2) x.1.property

{keyed_dispatch.generate(writers, codecs, params, args)}
{pinned_dispatch.generate(schema, params, args)}
end History
"""
    return names, laws
