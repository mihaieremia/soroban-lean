"""Generate and audit Lean accounting invariants over a persistent state model.

The role assigned to each Rust entrypoint is an explicit modeling assumption.
Inventory checks can reject mismatches. They cannot establish source refinement.
"""
import os
from pathlib import Path
import re

from . import effect_records
from .demo import new_run, offline
from .effect_records import Get, Let, MapSet, Set
from .evidence import fingerprint
from .execution import CheckError, digest, require, run, write_json
from .lean import signature_hashes, statement_hashes, theorem_commands
from .manifest import string, string_list
from .pipeline import ERRORS, read


# Nat encodes an abstract address and quantity. A successful credit fits the
# chosen Rust width and a debit needs sufficient balance. Failure is atomic.
_MODEL = """\
import SorobanLean.ProofAudit
import SorobanLean.SDK.MapLaws

namespace StorageModel

abbrev Address := Nat
abbrev Balances := List (Address × Nat)

def mass (m : Balances) : Nat := (m.map Prod.snd).sum
def balance (m : Balances) (a : Address) : Nat :=
  mass (m.filter fun e => e.1 == a)
def rest (m : Balances) (a : Address) : Balances :=
  m.filter fun e => e.1 != a
def put (m : Balances) (a : Address) (n : Nat) : Balances := (a, n) :: rest m a

theorem separate (m : Balances) (a : Address) :
    balance m a + mass (rest m a) = mass m := by
  induction m with
  | nil => rfl
  | cons p m ih =>
    unfold balance rest mass at *
    by_cases h : p.1 = a
    · simp [h]
      omega
    · simp [h]
      omega

theorem mass_put (m : Balances) (a : Address) (n : Nat) :
    mass (put m a n) + balance m a = mass m + n := by
  have h := separate m a
  change n + mass (rest m a) + balance m a = mass m + n
  omega

def Unique (m : Balances) : Prop := m.Pairwise fun x y => x.1 ≠ y.1

theorem put_unique (m : Balances) (h : Unique m) (a : Address) (n : Nat) :
    Unique (put m a n) := by
  apply List.pairwise_cons.mpr
  constructor
  · intro y hy
    exact Ne.symm (by simpa using (List.mem_filter.mp hy).2 : y.1 ≠ a)
  · exact List.Pairwise.filter _ h

structure State where
  field_@TOTAL@ : Nat
  field_@BALANCES@ : Balances

def maxValue : Nat := 2 ^ @WIDTH@ - 1
def Valid (s : State) : Prop := s.field_@TOTAL@ = mass s.field_@BALANCES@ ∧ s.field_@TOTAL@ ≤ maxValue ∧ Unique s.field_@BALANCES@

def credit (s : State) (a : Address) (amount : Nat) : State :=
  if s.field_@TOTAL@ + amount ≤ maxValue then
    ⟨s.field_@TOTAL@ + amount, put s.field_@BALANCES@ a (balance s.field_@BALANCES@ a + amount)⟩
  else s

def debit (s : State) (a : Address) (amount : Nat) : State :=
  if amount ≤ balance s.field_@BALANCES@ a then
    ⟨s.field_@TOTAL@ - amount, put s.field_@BALANCES@ a (balance s.field_@BALANCES@ a - amount)⟩
  else s

def transfer (s : State) (a b : Address) (amount : Nat) : State :=
  if amount ≤ balance s.field_@BALANCES@ a then credit (debit s a amount) b amount else s

theorem balance_put (m : Balances) (a : Address) (n : Nat) (q : Address) :
    balance (put m a n) q = if q = a then n else balance m q := by
  by_cases h : q = a
  · subst q
    have empty : (rest m a).filter (fun e => e.1 == a) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he
      have hn : e.1 ≠ a := by simpa using (List.mem_filter.mp he).2
      simp [hn]
    simp [balance, mass, put, empty]
  · have filter : (rest m a).filter (fun e => e.1 == q) = m.filter (fun e => e.1 == q) := by
      unfold rest
      rw [List.filter_filter]
      apply List.filter_congr
      intro e _
      by_cases he : e.1 = q
      · simp [he, h]
      · simp [he]
    simp [balance, put, h, Ne.symm h, filter, mass]

theorem transfer_effect (s : State) (h : Valid s) (a b : Address) (amount : Nat) (q : Address) :
    (transfer s a b amount).field_@TOTAL@ = s.field_@TOTAL@ ∧
    balance (transfer s a b amount).field_@BALANCES@ q =
      if amount ≤ balance s.field_@BALANCES@ a then
        (balance s.field_@BALANCES@ q - (if q = a then amount else 0)) +
          (if q = b then amount else 0)
      else balance s.field_@BALANCES@ q := by
  by_cases can : amount ≤ balance s.field_@BALANCES@ a
  · have splitMass := separate s.field_@BALANCES@ a
    have le : amount ≤ s.field_@TOTAL@ := by have := h.1; omega
    have ok := h.2.1
    simp only [transfer, debit, credit, can, ite_true, ok, Nat.sub_add_cancel le, balance_put]
    constructor
    · trivial
    by_cases eq : q = b
    · subst q
      by_cases hba : b = a <;> simp [hba]
    · simp only [eq, ite_false]
      by_cases hqa : q = a <;> simp [hqa]
  · simp [transfer, can]

open SorobanLean.Host.MapModel (Entries KeyCompare KeyLt)
open SorobanLean.SDK

-- Observe successful decoded reads with the fixture's missing-key default.
def Represents {κ ν ε δ : Type} (cmp : KeyCompare κ ε) (key : Address → κ)
    (decode : ν → Except δ Nat) (entries : Entries κ ν) (m : Balances) : Prop :=
  ∀ q, ∃ v, Map.get cmp decode entries (key q) = .ok v ∧ v.getD 0 = balance m q

variable {κ ν ε δ : Type} {cmp : KeyCompare κ ε} {key : Address → κ}
  {decode : ν → Except δ Nat} {entries mid finalMap : Entries κ ν}

theorem represents_set (laws : Map.ComparisonLaws cmp) (keys : Function.Injective key)
    (ordered : entries.Pairwise (KeyLt cmp)) {m : Balances}
    (prior : Represents cmp key decode entries m) {a : Address} {v : ν} {n : Nat}
    (write : Map.set cmp entries (key a) v = .ok mid) (value : decode v = .ok n) :
    Represents cmp key decode mid (put m a n) := by
  intro q
  rw [balance_put]
  by_cases same : q = a
  · subst q
    exact ⟨some n, Map.get_after_set_same laws write value, by simp⟩
  · rw [ite_eq_right same, Map.get_after_set_other laws ordered write (fun eq => same (keys eq))]
    exact prior q

-- The second operand is read from the intermediate SDK map. This also covers a = b.
theorem transfer_sdk (laws : Map.ComparisonLaws cmp) (keys : Function.Injective key)
    (ordered : entries.Pairwise (KeyLt cmp)) (s : State) (valid : Valid s)
    (prior : Represents cmp key decode entries s.field_@BALANCES@)
    (a b : Address) (amount : Nat) (can : amount ≤ balance s.field_@BALANCES@ a)
    (v w : ν) (seen : Option Nat)
    (first : Map.set cmp entries (key a) v = .ok mid)
    (decreased : decode v = .ok (balance s.field_@BALANCES@ a - amount))
    (read : Map.get cmp decode mid (key b) = .ok seen)
    (second : Map.set cmp mid (key b) w = .ok finalMap)
    (increased : decode w = .ok (seen.getD 0 + amount)) :
    Represents cmp key decode finalMap (transfer s a b amount).field_@BALANCES@ := by
  have middle := represents_set laws keys ordered prior first decreased
  obtain ⟨seen', read', hv⟩ := middle b
  have same := Except.ok.inj (read.symm.trans read')
  subst seen'
  rw [hv] at increased
  have result := represents_set laws keys (Map.set_ordered laws first) middle second increased
  have sep := separate s.field_@BALANCES@ a
  have le : amount ≤ s.field_@TOTAL@ := by have := valid.1; omega
  simpa only [transfer, debit, credit, can, ite_true, Nat.sub_add_cancel le, valid.2.1] using result

theorem credit_valid (s : State) (h : Valid s) (a : Address) (amount : Nat) :
    Valid (credit s a amount) := by
  have h' := mass_put s.field_@BALANCES@ a (balance s.field_@BALANCES@ a + amount)
  unfold credit
  split
  · refine ⟨?_, ?_, put_unique _ h.2.2 _ _⟩
    all_goals simp only [Valid] at *
    all_goals omega
  · exact h

theorem debit_valid (s : State) (h : Valid s) (a : Address) (amount : Nat) :
    Valid (debit s a amount) := by
  have h' := mass_put s.field_@BALANCES@ a (balance s.field_@BALANCES@ a - amount)
  unfold debit
  split
  · refine ⟨?_, ?_, put_unique _ h.2.2 _ _⟩
    all_goals simp only [Valid] at *
    all_goals omega
  · exact h

theorem transfer_valid (s : State) (h : Valid s) (a b : Address) (amount : Nat) :
    Valid (transfer s a b amount) := by
  unfold transfer
  split
  · exact credit_valid _ (debit_valid s h a amount) b amount
  · exact h

"""


def _identifier(name):
    return isinstance(name, str) and re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]*", name)


# Trusted inputs only. These shape checks catch misplaced declarations and proof
# holes. They are not a sandbox for Lean metaprogramming.
_COMMAND = re.compile(r"(--|/-|-/|#|\b(?:sorry|admit|sorryAx|axiom|theorem|lemma|def|namespace|"
                      r"import|run_cmd|set_option|syntax|macro|elab|unsafe|end)\b)")


def _check_custom(doc):
    predicate = doc["predicate"]
    require(isinstance(predicate, dict) and predicate.keys() == {"lean"} and string(predicate["lean"]),
            "expected total equal to sum of balances or a Lean predicate")
    claim = predicate["lean"]
    require(len(claim.splitlines()) == 1 and not _COMMAND.search(claim)
            and re.search(r"\bs\b", claim), "expected a single Lean expression over state s")
    proofs = doc.get("proofs")
    require(isinstance(proofs, dict) and proofs.keys() == set(doc["initializers"]) | doc["transitions"].keys()
            and all(string(body) and not _COMMAND.search(body) for body in proofs.values()),
            "expected a Lean tactic block per initializer and transition")


def _custom(doc, signatures):
    # Inline the predicate so its elaborated body is part of every type hash.
    body = f"({doc['predicate']['lean']} : Prop)"
    predicate = f"(fun (s : State) => {body})"
    lines, names, cases = [], [], []

    def emit(name, claim, proof):
        names.append(f"StorageModel.{name}")
        if signatures:
            lines.append(f"def {name} : Prop := {claim}")
        else:
            lines.append(f"theorem {name} : {claim} := by")
            lines.extend(f"  {line}" for line in proof)
        lines.append("")

    def tactics(name, target, valid):
        if signatures:
            return []
        return [f"let after := {target}", f"have validAfter : Valid after := {valid}",
                f"change {predicate} after", *doc["proofs"][name].splitlines()]

    for name in sorted(doc["initializers"]):
        emit(f"custom_init_{name}", f"{predicate} call_{name}",
             tactics(name, f"call_{name}", f"init_{name}"))
        cases.append(f"| start_{name} => exact custom_init_{name}")
    for name, role in sorted(doc["transitions"].items()):
        args = "a b" if role == "transfer" else "a"
        target = f"call_{name} s {args} amount"
        claim = (f"∀ (s : State), Valid s → {body} → "
                 f"∀ ({args} : Address) (amount : Nat), {predicate} ({target})")
        emit(f"custom_step_{name}", claim,
             [f"intro s h ih {args} amount", *tactics(name, target, f"preserve_{name} s h {args} amount")])
        cases.append(f"| next_{name} s prev {args} amount ih => "
                     f"exact custom_step_{name} s (all_reachable prev) ih {args} amount")
    emit("custom_reachable", f"∀ (s : State), Reachable s → {body}",
         ["intro s h", "induction h with", *cases, "| rollback _ _ ih => exact ih"])
    return lines, names


def _schema(doc):
    required = {"format", "state", "predicate", "initializers", "transitions", "id"}
    require(isinstance(doc, dict) and required <= doc.keys() <= required | {"kind", "description", "proofs"}
            and doc["format"] == "srbl-storage-invariant-v1"
            and doc.get("kind", "storage-invariant") == "storage-invariant" and string(doc["id"])
            and ("description" not in doc or string(doc["description"])), "invalid storage invariant")
    state = doc["state"]
    require(isinstance(state, dict) and len(state) == 2 and all(_identifier(f) for f in state),
            "expected one total and one balance map")
    totals = [field for field, ty in state.items() if ty in ("u32", "u64", "u128")]
    require(len(totals) == 1, "expected one unsigned scalar total")
    total = totals[0]
    balances, = state.keys() - {total}
    ty = state[total]
    require(state[balances] == f"Map<Address,{ty}>", "balance map must match the total width")
    expected = {"eq": [{"storage": total}, {"sum": {"storage": balances}}]}
    init, steps = doc["initializers"], doc["transitions"]
    require(string_list(init) and init and len(set(init)) == len(init)
            and isinstance(steps, dict) and steps and not set(init).intersection(steps)
            and all(_identifier(k) for k in [*init, *steps])
            and all(v in ("credit", "debit", "transfer") for v in steps.values()),
            "expected distinct initializers and credit, debit or transfer transitions")
    if doc["predicate"] == expected:
        require("proofs" not in doc, "built-in accounting predicate uses generated proofs")
    else:
        _check_custom(doc)
    return total, balances, ty


def compile_invariant(doc, *, signatures=False):
    """Return Lean source and the expected local theorem names for an audited run."""
    total, balances, ty = _schema(doc)
    source = _MODEL.replace("@WIDTH@", ty[1:]).replace("@TOTAL@", total).replace("@BALANCES@", balances)
    declarations, constructors, cases, names = [], [], [], []
    for name in sorted(doc["initializers"]):
        declarations.append(f"""def call_{name} : State := ⟨0, []⟩
theorem init_{name} : Valid call_{name} := by
  exact ⟨rfl, Nat.zero_le _, List.Pairwise.nil⟩
""")
        constructors.append(f"  | start_{name} : Reachable call_{name}")
        cases.append(f"  | start_{name} => exact init_{name}")
        names.append(f"StorageModel.init_{name}")
    for name, role in sorted(doc["transitions"].items()):
        args = "a b" if role == "transfer" else "a"
        binders = f"({args} : Address) (amount : Nat)"
        application = f"call_{name} s {args} amount"
        declarations.append(f"""def call_{name} (s : State) {binders} : State :=
  {role} s {args} amount
theorem preserve_{name} (s : State) (h : Valid s) {binders} :
    Valid ({application}) := {role}_valid s h {args} amount
""")
        before = f"balance s.field_{balances}"
        if role == "transfer":
            total_after = f"s.field_{total}"
            post = (f"if amount ≤ {before} a then ({before} q - (if q = a then amount else 0)) "
                    f"+ (if q = b then amount else 0) else {before} q")
            proof = "transfer_effect s h a b amount q"
        else:
            guard = f"s.field_{total} + amount ≤ maxValue" if role == "credit" else f"amount ≤ {before} a"
            op = "+" if role == "credit" else "-"
            total_after = f"if {guard} then s.field_{total} {op} amount else s.field_{total}"
            post = f"if {guard} ∧ q = a then {before} q {op} amount else {before} q"
            proof = (f"by\n  by_cases can : {guard} <;> by_cases key : q = a <;> "
                     f"simp [call_{name}, {role}, can, key, balance_put]")
        valid = "(h : Valid s) " if role == "transfer" else ""
        declarations.append(f"""theorem post_{name} (s : State) {valid}{binders} (q : Address) :
    ({application}).field_{total} = ({total_after}) ∧
    balance ({application}).field_{balances} q = ({post}) := {proof}
""")
        names.append(f"StorageModel.post_{name}")
        constructors.append(f"  | next_{name} (s : State) (h : Reachable s) {binders} : Reachable ({application})")
        cases.append(f"  | next_{name} s _ {args} amount ih => exact preserve_{name} s ih {args} amount")
        names.append(f"StorageModel.preserve_{name}")
    names.append("StorageModel.represents_set")
    if "transfer" in doc["transitions"].values():
        names.append("StorageModel.transfer_sdk")
    constructors.append("  | rollback (s : State) (h : Reachable s) : Reachable s")
    cases.append("  | rollback _ _ ih => exact ih")
    names.append("StorageModel.all_reachable")
    lines = [source, *declarations, "inductive Reachable : State → Prop where", *constructors, "",
             "theorem all_reachable {s : State} (h : Reachable s) : Valid s := by",
             "  induction h with", *cases, ""]
    if "proofs" in doc:
        custom, targets = _custom(doc, signatures)
        lines.extend(["set_option autoImplicit false", *custom])
        names = targets if signatures else names + targets
    lines.extend(["end StorageModel", ""])
    if not signatures:
        lines.extend([theorem_commands(names, True), "#assert_module_standard_axioms", ""])
    return "\n".join(lines), names


def _check_action(row, role, total, balances, ty):
    """Match the ordered writes and the origin of each operand, allowing local renaming."""
    inputs = row["inputs"]
    require(isinstance(inputs, dict) and isinstance(row["effects"], list), "missing method shape")
    effects = effect_records.of(row)
    require(row["output"] is None and len(effects) == (3 if role == "init" else 6),
            "unexpected output or effect count")
    bind = effect_records.bind_of
    # Records compare field by field, every optional field included. A record
    # equals the template exactly when the producer dict had the same keys.
    if role == "init":
        require(not inputs, "initializer must have no arguments")
        m = bind(effects[0])
        expected = [Let(bind=m, value=f"Map::new(&{row['env']})"),
                    Set(field=total, value=f"0{ty}")]
    else:
        owners = [k for k, v in inputs.items() if v == "Address"]
        amounts = [k for k, v in inputs.items() if v == ty]
        move = role == "transfer"
        require(len(owners) == (2 if move else 1) and len(amounts) == 1
                and len(inputs) == len(owners) + 1, "unexpected account or amount parameters")
        amount, = amounts
        m = bind(effects[0 if move else 1])
        expected = []
        if not move:
            t = bind(effects[0])
            expected.append(Get(field=total, bind=t))
        expected.append(Get(field=balances, bind=m))
        for index, owner in enumerate(owners):
            op = "+" if role == "credit" or index == 1 else "-"
            prior = bind(effects[len(expected)])
            expected += [Let(bind=prior, value=f"{m}.get({owner}.clone()).unwrap_or(0)"),
                         MapSet(variable=m, index=owner, value=f"{prior}{op}{amount}")]
        if not move:
            expected.append(Set(field=total, value=f"({t}{op}{amount})"))
    require(None not in (m, *(bind(e) for e in expected if isinstance(e, Let))), "template local is unbound")
    expected.append(Set(field=balances, value=m))
    locals_ = {bind(e): f"Map<Address,{ty}>" if bind(e) == m else ty
               for e in expected if bind(e) is not None}
    require(row["local_types"] == locals_, "unexpected local types")
    require(effects == expected, f"ordered effects do not implement the {role} template")


def check_effects(doc, effects):
    total, balances, ty = _schema(doc)
    require(isinstance(effects, dict) and effects.get("format") == "srbl-storage-effects-v1" and effects["status"] == "supported"
            and not effects["diagnostics"], "need a supported storage inventory")
    fields = effects["fields"]
    require(fields.keys() == doc["state"].keys() and all(
        fields[k]["storage"] == "persistent" and fields[k]["type"] == v for k, v in doc["state"].items()),
        "storage fields or types differ from specification")
    roles = {**{k: "init" for k in doc["initializers"]}, **doc["transitions"]}
    require(roles.keys() == effects["endpoints"].keys(), "every endpoint must have exactly one role")
    for name, role in roles.items():
        try:
            _check_action(effects["endpoints"][name], role, total, balances, ty)
        except ERRORS as error:
            raise CheckError(f"{name}: {error}") from error


def verify(spec: Path, out: Path, effects: dict | None = None, library: Path | None = None):
    """Prove the declared transition model. No ABI or Rust equivalence credit."""
    offline()
    out = new_run(out)
    home = (library or Path(os.environ.get("SRBL_HOME", "."))).resolve()
    report = dict(format="srbl-storage-invariant-report-v1", directory=str(out), status="error",
                  exit_code=2, diagnostics=[], correspondence="open", scope="explicit accounting model",
                  assumptions=["A persistent total and address map start at zero and empty.",
                               "The listed roles exhaust transitions. Arithmetic failure rolls back atomically.",
                               "Addresses preserve equality. Lookup defaults to zero. No expiry or external writes.",
                               "Rust, SDK, authorization and host equivalence remain open."])
    try:
        report["spec_sha256"] = digest(spec)
        doc = read(spec)
        source, names = compile_invariant(doc)
        report.update(id=doc["id"], roles=dict(initializers=doc["initializers"], transitions=doc["transitions"]),
                      predicate=doc["predicate"], state=doc["state"], effects_check="absent")
        if effects is not None:
            require(isinstance(effects, dict), "expected an effects inventory")
            report.update(effects_sha256=fingerprint(effects), source_sha256=effects.get("source_sha256"),
                          effects_check="blocked")
            write_json(out / "effects.json", effects)
            check_effects(doc, effects)
            report["effects_check"] = "matched_template"
        expected = {}
        if "proofs" in doc:
            signatures, targets = compile_invariant(doc, signatures=True)
            fixed = out / "Signatures.lean"
            fixed.write_text(signatures)
            expected = signature_hashes(fixed, targets, home, out)
            report["signatures_sha256"] = digest(fixed)
            report["expected_types"] = expected
        proof = out / "Accounting.lean"
        proof.write_text(source)
        report["model_sha256"] = digest(proof)
        log = out / "lean.log"
        run(["lake", "env", "lean", "--root", out, proof], home, log, timeout=120)
        require(proof.read_text() == source and digest(spec) == report["spec_sha256"],
                "specification or generated model changed")
        report["theorem_types"] = statement_hashes(log, names)
        if expected:
            require(fixed.read_text() == signatures and all(
                report["theorem_types"][name] == pin for name, pin in expected.items()),
                "generated statement or independently elaborated custom theorem type changed")
        report["sha256"] = fingerprint({k: v for k, v in report.items()
                                       if k not in ("status", "exit_code", "directory")})
        report.update(status="checked_under_model", exit_code=0)
    except ERRORS as error:
        report["diagnostics"].append(str(error))
    write_json(out / "report.json", report)
    return report
