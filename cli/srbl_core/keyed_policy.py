"""Specialize the existing JSON record invariant to the decoded getter and writers."""
from .evidence import fingerprint
from .execution import CheckError, require
from .invariant_compiler import _Projection, _identifier
from .manifest import shape
from .storage_operations import checked_fields, parameters
from . import record_values

SIGNED = {"i32", "i64", "i128"}
UNSIGNED = {"u32", "u64", "u128"}


def project(subject, spec):
    shape(spec, ("name", "kind", "scope", "expression", "preserve"), "record invariant")
    _identifier(spec["name"])
    require(spec["kind"] == "invariant" and spec["scope"] == "contract", "expected contract invariant")
    reader = subject["transition"]
    slot = _identifier(reader["endpoint"].split("::")[-1])
    compiler = _Projection()
    term = compiler.expr(spec["expression"])
    require(compiler.state_only and compiler.kinds == {slot: "records"} and not compiler.names["external"],
            "requires a state predicate on fields of this getter alone")
    record = _identifier(reader["value_type"])
    types = [t for t in subject["schema"]["types"] if t["name"] == record and t["kind"] == "struct"]
    require(len(types) == 1, "getter must return a known record")
    members = {f["name"]: f["type"] for f in types[0]["fields"]}
    assignments = []
    for field in sorted(compiler.groups["records"][slot]):
        ty = members.get(field)
        require(isinstance(ty, str) and ty in SIGNED | UNSIGNED, f"unsupported numeric field {field}")
        value = f"v.f_{field}"
        projected = f"{value}.toInt" if ty in SIGNED else f"Int.ofNat {value}.toNat"
        assignments.append(f"f_{field} := {projected}")
    declarations = compiler.prelude(term, False).split("namespace SrblInvariant\n", 1)[1]
    return record, slot, declarations, ", ".join(assignments)


def bind(subject, report):
    if subject["transition"]["format"] != "srbl-storage-operation-v1" or not subject.get("writers"):
        return None
    rows = [r for r in report.get("obligations", []) if r.get("source") == "invariant"]
    if not rows:
        return None
    require(len(rows) == 1, "expected a single locked invariant")
    row = rows[0]
    spec = row["predicate"]
    require(row["sha256"] == fingerprint(spec), "changed record predicate")
    inventory = sorted(report["repository"]["inventory"])
    require(row["entrypoints"] == inventory, "different invariant endpoint inventory")
    metadata = dict(spec_sha256=row["sha256"], status="open", inventory=inventory)
    try:
        preserve = spec["preserve"]
        shape(preserve, ("endpoints", "on_success", "on_failure"), "invariant coverage")
        require(preserve["on_success"] is True and preserve["on_failure"] is True and
                (preserve["endpoints"] == "*" or sorted(preserve["endpoints"]) == inventory),
                "incomplete invariant coverage")
        project(subject, spec)
    except (CheckError, KeyError, TypeError, ValueError) as err:
        return dict(metadata, diagnostic=str(err))
    subject["record_policy"] = spec
    return dict(metadata, interpretation="getter_name_present_record", writers=[
        dict(endpoint=w["endpoint"], operation=w["operation"], status="open",
             premise="exclude_matching_removal" if w["operation"] == "remove" else "prove_input_predicate")
        for w in subject["writers"]], premises=["initial", "snapshot_changes", "same_contract_calls",
                                              "remaining_endpoints", "source_correspondence"])


def generate(subject):
    record, slot, decls, fields = project(subject, subject["record_policy"])
    params, args = parameters(subject["transition"])
    query = "target ctx" + args
    claims = ["policy_committed", "policy_failed", "policy_history"]
    uses_products = False
    reductions = []
    proved = []
    for i, writer in enumerate(subject["writers"]):
        binders, values = parameters(writer, "w")
        name = "policy_writer_" + str(i)
        claims.append(name)
        expected = ("False" if writer["operation"] == "remove" else
                    f"RecordPolicy.invariant (RecordPolicy.project {record_values.render(writer, 'w')})")
        reductions.append(f"""
theorem {name} (ctx : Context){params}{binders} (s t : State)
    (same : ({query}).key = (Writer{i}.target ctx{values}).key)
    (ok : runTx (Writer{i}.operation ctx{values}) s = (.ok (), t)) :
    policy (({query}).read t) ↔ {expected} := by
  have post := policy_committed ctx{args} (.call{i}{values}) s t ok
  have key : ({query}).key = (edit ctx{args} (.call{i}{values})).key := same
  rw [key, ite_eq_left rfl] at post
  exact post
""")
        products = []
        if record_values.sufficient(writer, subject["record_policy"]["expression"], subject["schema"], products):
            claim = f"policy_input_{i}"
            claims.append(claim)
            bounds = [f"  have bound{j} := w{j}.toNat_lt" for j, ty in enumerate(writer["inputs"])
                      if ty in ("u32", "u64")]
            for j, field in checked_fields(writer):
                bounds.append(record_values.arithmetic_bounds(field, "w", j))
            if "value_slot" in writer:
                for j, (field, info) in enumerate(record_values.numeric_fields(writer, subject["schema"]).items()):
                    if info["source"] in ("u32", "u64"):
                        term = f"w{writer['value_slot']}.f_{_identifier(field)}"
                        bounds.append(f"  have fieldBound{j} := {term}.toNat_lt")
            uses_products |= bool(products)
            projection = f"(RecordPolicy.project {record_values.render(writer, 'w')})"
            for j, (parts, x, y, interval) in enumerate(products):
                terms = [_Projection().expr(p, "int", state=projection) for p in parts]
                corners = " ".join(f"({v})" for v in (*x, *y, *interval))
                tactic = "(by simp [RecordPolicy.project, BitVec.toInt] <;> omega)"
                bounds.append(f"  have product{j} := SorobanLean.SDK.RecordBounds.product "
                              f"{terms[0]} {terms[1]} {corners} {tactic} {tactic} (by decide +kernel)")
                bounds.append(f"  simp [RecordPolicy.project, BitVec.toInt] at product{j}")
            reductions.append(f"""
theorem {claim}{binders} : {expected} := by
{chr(10).join(bounds)}
  simp [RecordPolicy.invariant, RecordPolicy.project, BitVec.toInt]
  all_goals repeat' first | omega | apply And.intro | split
""")
            proved.append(f"  | call{i}{values} => exact {claim}{values}")
    write_param = f"""    (write : ∀ ctx a, .call (.write a) (.write (.ok ())) ∈ rs →
      ({query}).key = (edit ctx{args} a).key → policy (.ok (edit ctx{args} a).value))
"""
    evidence = "write"
    automatic = ""
    if len(proved) == len(subject["writers"]):
        write_param = ""
        evidence = f"(fun ctx a _ _ => policy_all_edits ctx{args} a)"
        claims += ["policy_all_edits", "policy_local_history", "policy_initialized_history"]
        automatic = f"""
theorem policy_all_edits (ctx : Context){params} (a : Call) :
    policy (.ok (edit ctx{args} a).value) := by
  cases a with
{chr(10).join(proved)}

theorem policy_local_history (ctx : Context){params} (xs : List Call) (s : State)
    (initial : policy (({query}).read s)) :
    policy ((operation ctx{args}).run (KeyedHistory.execute (action ctx) xs s).2).1 :=
  preserves ctx{args} s xs policy initial (fun a _ _ _ _ _ => policy_all_edits ctx{args} a)

theorem policy_initialized_history (ctx : Context){params} (a : Call) (s t : State)
    (xs : List Call)
    (same : ({query}).key = (edit ctx{args} a).key)
    (ok : runTx (action ctx a) s = (.ok (), t)) :
    policy ((operation ctx{args}).run (KeyedHistory.execute (action ctx) xs t).2).1 := by
  apply policy_local_history ctx{args} xs t
  apply (policy_committed ctx{args} a s t ok).mpr
  rw [same, ite_eq_left rfl]
  exact policy_all_edits ctx{args} a
"""
    same_evidence = "same"
    same_param = f"""    (same : ∀ ctx i recover pre r post, .call (.external i recover) (.external r) ∈ rs →
      ctx.contractId = i.contract → runInstalled ctx{args} i recover pre = (some r, post) →
      policy (({query}).read pre) → policy (({query}).read post))"""
    if automatic:
        claims.append("policy_same_contract")
        automatic += f"""
open KeyedHistory.Interleave SorobanLean.SDK.PinnedDispatch

theorem policy_same_contract (ctx : Context){params} (i : Dispatch.Target) (recover : Bool)
    (pre : State) (r : Response) (post : State) (same : ctx.contractId = i.contract)
    (ran : runInstalled ctx{args} i recover pre = (some r, post))
    (initial : policy (({query}).read pre)) : policy (({query}).read post) := by
  cases h : Dispatch.prepare (writerRegistry{args}) ctx pre i with
  | error e =>
    have frame := SorobanLean.SDK.PinnedDispatch.History.preflight_frame
      (writerRegistry{args}) ctx i recover pre ⟨e, h⟩
    unfold runInstalled at ran
    split at ran
    · split at ran
      · cases ran
      · cases ran
        have eq : ({query}).read (invokeTx (writerRegistry{args}) ctx i recover pre).2 =
            ({query}).read pre := SorobanLean.SDK.StorageCodecs.ledgerGet_congr_slot _ _ _ _ _ _ _ (congrFun frame _)
        change policy (({query}).read (invokeTx (writerRegistry{args}) ctx i recover pre).2)
        rw [eq]
        exact initial
    · cases ran
  | ok b =>
    obtain ⟨symbol, publicName, allowed⟩ :=
      SorobanLean.SDK.PinnedDispatch.History.preflight_ready _ _ _ _ _ h
    obtain ⟨_, _, a, encoded⟩ := installed_identity ctx{args} i recover pre r post ran
    have matched := (dispatch_exact _ _ _).mpr encoded
    have pinned : installed ctx pre i.contract artifactHash = true := by
      unfold runInstalled at ran
      split at ran
      · assumption
      · cases ran
    rw [installed_bound ctx{args} i recover pre a pinned matched symbol publicName allowed,
        dispatch_bound ctx{args} i.contract i recover pre a matched] at ran
    cases ran
    exact same_edit_preserves ({query}) i recover (edit ctx{args} a) same policy
      (policy_all_edits ctx{args} a) pre initial
"""
        same_param = ""
        same_evidence = f"(fun ctx i recover pre r post _ => policy_same_contract ctx{args} i recover pre r post)"
    conditions = f"""    (boundary : ∀ pre post, .boundary pre post ∈ rs →
      policy ((target pre.ctx{args}).read pre.state) → policy ((target post.ctx{args}).read post.state)){chr(10) + write_param + same_param if same_param else ""}"""
    installed = ""
    if automatic:
        claims += ["policy_initialized_installed", "policy_checked_boundaries",
                   "policy_snapshot_history", "policy_snapshot_initialized"]
        installed = f"""
theorem policy_initialized_installed {params} (a : Call) (pre s t : Snapshot)
    (xs : SorobanLean.SDK.PinnedDispatch.History.Script Call T_{record})
    (rs : List (SorobanLean.SDK.PinnedDispatch.History.Receipt Call T_{record}))
    (matching : (target pre.ctx{args}).key = (edit pre.ctx{args} a).key)
    (first : installedStep{args} (.write a) pre = (.write (.ok ()), s))
    (ran : SorobanLean.SDK.PinnedDispatch.History.execute (installedStep{args}) xs s = (rs, t))
{conditions} :
    policy ((target t.ctx{args}).read t.state) := by
  refine policy_history{args} xs s t rs ran ?_ boundary
  simp only [installedStep, runStep] at first
  split at first
  · cases h : runTx (action pre.ctx a) pre.state with
    | mk r post =>
      rw [h] at first
      cases first
      apply (policy_committed pre.ctx{args} a pre.state post h).mpr
      rw [matching, ite_eq_left rfl]
      exact policy_all_edits pre.ctx{args} a
  · cases first

theorem policy_checked_boundaries {params} (s : Snapshot)
    (rs : List (SorobanLean.SDK.PinnedDispatch.History.Receipt Call T_{record}))
    (ok : checkBoundaries (target s.ctx{args}) rs = true) :
    ∀ pre post, .boundary pre post ∈ rs →
      policy ((target pre.ctx{args}).read pre.state) → policy ((target post.ctx{args}).read post.state) := by
  intro pre post mem before
  have eq : (target post.ctx{args}).read post.state = (target pre.ctx{args}).read pre.state :=
    boundaries_read (target s.ctx{args}) rs ok pre post mem
  rw [eq]
  exact before

theorem policy_snapshot_history {params}
    (xs : SorobanLean.SDK.PinnedDispatch.History.Script Call T_{record}) (s t : Snapshot)
    (rs : List (SorobanLean.SDK.PinnedDispatch.History.Receipt Call T_{record}))
    (ran : SorobanLean.SDK.PinnedDispatch.History.execute (installedStep{args}) xs s = (rs, t))
    (initial : policy ((target s.ctx{args}).read s.state))
    (ok : checkBoundaries (target s.ctx{args}) rs = true) :
    policy ((target t.ctx{args}).read t.state) :=
  policy_history{args} xs s t rs ran initial (policy_checked_boundaries{args} s rs ok)

theorem policy_snapshot_initialized {params} (a : Call) (pre s t : Snapshot)
    (xs : SorobanLean.SDK.PinnedDispatch.History.Script Call T_{record})
    (rs : List (SorobanLean.SDK.PinnedDispatch.History.Receipt Call T_{record}))
    (matching : (target pre.ctx{args}).key = (edit pre.ctx{args} a).key)
    (first : installedStep{args} (.write a) pre = (.write (.ok ()), s))
    (ran : SorobanLean.SDK.PinnedDispatch.History.execute (installedStep{args}) xs s = (rs, t))
    (ok : checkBoundaries (target s.ctx{args}) rs = true) :
    policy ((target t.ctx{args}).read t.state) :=
  policy_initialized_installed{args} a pre s t xs rs matching first ran (policy_checked_boundaries{args} s rs ok)
"""
    return ["History." + n for n in claims], uses_products, f"""
namespace History
open KeyedHistory SorobanLean.SDK.PinnedDispatch.History

namespace RecordPolicy
{decls}
def project (v : T_{record}) : State := {{ slot_{slot} := {{ {fields} }} }}
end RecordPolicy

def policy : Except HostError (Option T_{record}) → Prop
  | .ok (some v) => RecordPolicy.invariant (RecordPolicy.project v)
  | _ => False

theorem policy_committed (ctx : Context){params} (a : Call) (s t : State)
    (ok : runTx (action ctx a) s = (.ok (), t)) :
    policy (({query}).read t) ↔
      if ({query}).kc.encode ({query}).key = ({query}).kc.encode (edit ctx{args} a).key
      then policy (.ok (edit ctx{args} a).value) else policy (({query}).read s) := by
  rw [binding ctx{args}] at ok
  rw [KeyedHistory.step _ _ ok]
  unfold predict
  simp only
  split <;> simp_all only [iff_self]

{chr(10).join(reductions)}{chr(10) + automatic if automatic else ""}

theorem policy_failed (ctx : Context){params} (a : Call) (s t : State) (e : HostError)
    (bad : runTx (action ctx a) s = (.error e, t)) :
    policy (({query}).read t) ↔ policy (({query}).read s) := by
  rw [read_after_failure _ bad]

theorem policy_history {params}
    (xs : SorobanLean.SDK.PinnedDispatch.History.Script Call T_{record}) (s t : Snapshot)
    (rs : List (SorobanLean.SDK.PinnedDispatch.History.Receipt Call T_{record}))
    (ran : SorobanLean.SDK.PinnedDispatch.History.execute (installedStep{args}) xs s = (rs, t))
    (initial : policy ((target s.ctx{args}).read s.state))
{conditions} :
    policy ((target t.ctx{args}).read t.state) := by
  have checked := installed_history{args} xs s
  rw [ran] at checked
  change Checked (installedSpec{args}) s rs t at checked
  unfold installedSpec at checked
  exact checked.preserve policy initial boundary {evidence} {same_evidence}
{installed}
end History
"""


def replayed(metadata, subject, statements):
    """Credit writer predicates only when the corresponding theorem has replayed."""
    if not metadata or "record_policy" not in subject:
        return metadata
    writers = []
    for i, (writer, row) in enumerate(zip(subject["writers"], metadata["writers"], strict=True)):
        theorem = f"RecordProof.Ledger.History.policy_input_{i}"
        if record_values.sufficient(writer, subject["record_policy"]["expression"], subject["schema"]):
            require(theorem in statements, "missing constructed input proof")
            row = dict(row, status="checked_under_model", theorem=theorem)
        writers.append(row)
    if writers and all(w["status"] == "checked_under_model" for w in writers):
        claims = ["RecordProof.Ledger.History.policy_initialized_" + suffix
                  for suffix in ("history", "installed")]
        require(all(name in statements for name in claims), "missing initialization proof")
        same = "RecordProof.Ledger.History.policy_same_contract"
        require(same in statements, "missing same-contract proof")
        snapshots = ["RecordProof.Ledger.History.policy_" + suffix for suffix in
                     ("checked_boundaries", "snapshot_history", "snapshot_initialized")]
        require(all(name in statements for name in snapshots), "missing snapshot proof")
        metadata = dict(metadata, same_contract_theorem=same,
                        snapshots=dict(status="conditional_under_model", theorems=snapshots,
                                       requires="checkBoundaries", concrete_receipts_checked=False),
                        premises=[p for p in metadata["premises"] if p != "same_contract_calls"])
        metadata = dict(metadata, initialization=dict(
            status="checked_under_model", theorems=claims,
            requires=["successful_matching_write", "snapshot_changes"]))
    return dict(metadata, writers=writers)
