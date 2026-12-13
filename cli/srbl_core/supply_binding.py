"""Compose regenerated storage models with a contract-wide finite-map supply predicate."""
import hashlib
from pathlib import Path
import re

from . import storage_binding, storage_records, type_compiler
from .evidence import fingerprint
from .execution import digest, require


def _slot(spec_name, key, variants):
    """Match a unique snake_case spelling or exact enum variant."""
    def aliases(name):
        return {name, re.sub(r"(?<!^)(?=[A-Z])", "_", name).lower()}

    require([name for name in variants if spec_name in aliases(name)] == [key],
            f"missing or ambiguous storage key for {spec_name}")


def _models(scan, bindings, inventory):
    require(len(scan["packages"]) == 1 and len(inventory) == 2, "need a single initializer and reader")
    require(bindings and bindings.get("sha256") == fingerprint({k: v for k, v in bindings.items() if k != "sha256"}),
            "missing or changed storage evidence")
    package, project = next(iter(scan["packages"].items()))
    require(sorted(bindings["endpoints"]) == sorted(package + "::" + ep["name"]
            for ep in project["endpoints"]) == inventory, "different storage endpoint inventory")
    crate = (Path(scan["workspace"]) / project["project"]["contract"]).parent
    schema = type_compiler.extract(Path(project["wasm"]["path"]), crate=crate)
    methods, shared, names = {}, None, []
    for ep in project["endpoints"]:
        target = package + "::" + ep["name"]
        row = bindings["endpoints"][target]
        require(row["status"] == "checked_under_model" and row.get("replay") == "passed",
                f"missing checked storage model for {target}")
        root, funs, pins, _, subject = storage_binding._subject(scan, project, ep, row["dependency_graph"])
        subject["schema_sha256"] = fingerprint(schema)
        require(subject == row["subject"] and root == row["root"] and
                subject["wasm_sha256"] == schema["wasm_sha256"], "storage subject changed")
        code, declarations, binding = storage_records.generate(funs.read_text(), root, ep["abi"], schema)
        require(binding == row["binding"] and set(declarations) == row["statements"].keys() and
                row["proof_sha256"] == hashlib.sha256(code.encode()).hexdigest() and
                all(digest(file) == pin for file, pin in pins.items()), "changed storage model")
        role = "ResetProof" if binding["write"] else "LookupProof"
        require(role not in methods, "expected complementary storage endpoints")
        common, body = code.split("\nnamespace RecordBinding\n")
        header = common.split("#audit_local_soroban_theorem", 1)[0]
        if shared is None:
            shared = header
            names.extend(n for n in declarations if n.startswith("SrblTypes."))
        require(shared == header, "storage models use different types")
        model = body.split("\nend RecordBinding\n", 1)[0]
        names.extend(role + ".RecordBinding." + n.rsplit(".", 1)[1] for n in declarations
                     if n.startswith("RecordBinding."))
        methods[role] = dict(target=target, root=root.split(".", 1)[1], binding=binding,
                             lean=f"namespace {role}\nnamespace RecordBinding\n{model}\nend RecordBinding\nend {role}\n")
    return schema, methods, shared, names


def compose(spec, scan, bindings, inventory):
    """Use only the checked generated programs from pinned inputs, never a saved Lean file."""
    schema, methods, shared, names = _models(scan, bindings, inventory)
    reset, lookup = methods["ResetProof"], methods["LookupProof"]
    b = reset["binding"]
    require(all(b[k] == lookup["binding"][k] for k in ("key", "book", "row", "durability")),
            "initializer and reader use different schemas")
    left, right = spec["expression"]["eq"]
    total, book, field = left["storage"], right["sum"]["collection"], right["sum"]["field"]
    keys, = [d for d in schema["types"] if d["name"] == b["key"]]
    record, = [d for d in schema["types"] if d["name"] == b["row"]]
    variants = [v["name"] for v in keys["variants"]]
    _slot(book, b["book"], variants)
    _slot(total, b["total"], variants)
    require(record["kind"] == "struct" and [f["type"] for f in record["fields"] if f["name"] == field] == ["i128"],
            "supply requires an i128 record field")
    require(b["durability"] == "persistent", "supply layout requires persistent cells")
    source = _BRIDGE
    for token, value in dict(BOOK=book, TOTAL=total, FIELD=field, ROW=b["row"], KEY=b["key"],
                             MAPKEY=b["book"], TOTALKEY=b["total"], RESET=reset["root"], READ=lookup["root"]).items():
        source = source.replace("@" + token + "@", value)
    names.extend("SupplyBinding." + name for name in re.findall(r"^theorem (\w+)", source, re.M))
    report = dict(status="generated", correspondence="open", initializer=reset["target"], reader=lookup["target"],
                  book=b["book"], total=b["total"], record=b["row"], field=field, theorems=names,
                  assumptions=["A fixed ledger context is used across the modeled history.",
                               "The history starts from a represented valid book or a successful initialization.",
                               "The address projection models keys as integers. Storage aliases follow the selected enum.",
                               "Mixed edits use a reference transition. Each mutator needs its own simulation proof.",
                               "The two interpreted storage actions cover these methods only. CPU and memory are excluded."])
    return "import SorobanLean.SDK.SupplyLedger\n" + shared + reset["lean"] + lookup["lean"], source, report


_BRIDGE = """
namespace SupplyBinding
open SorobanLean.Host SorobanLean.Host.LedgerState
open SorobanLean.SDK.StorageCodecs SorobanLean.SDK.TypedStorage

abbrev Address := StellarAsset.Address
abbrev Position := SrblTypes.T_@ROW@

def project (p : Position) : SrblInvariant.Entry_@BOOK@ := ⟨p.f_@FIELD@.toInt⟩

def accounts (c : Context) := ResetProof.RecordBinding.book c ResetProof.RecordBinding.@KEY@.@MAPKEY@
def supply (c : Context) := ResetProof.RecordBinding.supply c ResetProof.RecordBinding.@KEY@.@TOTALKEY@

def decode (c : Context) (id : Address → Int) (s : State) : Option SrblInvariant.State :=
  match (accounts c).read s, (supply c).read s with
  | .ok (some rows), .ok (some n) =>
    some { slot_@BOOK@ := SrblInvariant.projectRows id project rows.val, slot_@TOTAL@ := n.toInt }
  | _, _ => none

def Reconciled (c : Context) (id : Address → Int) (s : State) : Prop :=
  ∃ x, decode c id s = some x ∧ SrblInvariant.invariant x ∧ SrblInvariant.validProjection x

variable (c : Context) (id : Address → Int) (s t : State)

open SorobanLean.SDK.SupplyLedger

def schema : Schema Address Position :=
  ⟨ValCodec.address, SrblTypes.T_@ROW@.codec, fun p => p.f_@FIELD@.toInt⟩

def layout : Layout SrblTypes.T_@KEY@ (BitVec 128) :=
  ⟨c, .persistent, SrblTypes.T_@KEY@.codec.toKeyCodec,
    .v_@MAPKEY@, .v_@TOTALKEY@, (by intro h; cases h),
    ValCodec.i128Bits, BitVec.toInt, BitVec.ofInt 128⟩

theorem reconciliation_iff (inj : ∀ a b, id a = id b → a = b) :
    Reconciled c id s ↔ Conserved schema (layout c) s := by
  constructor
  · rintro ⟨x, h, inv, _⟩
    unfold decode at h
    split at h
    · rename_i rows n book total
      cases h
      refine ⟨rows, n, ⟨book, total⟩, ?_⟩
      simpa [SrblInvariant.invariant, SrblInvariant.projectRows, project,
        sum, SorobanLean.SDK.Map.sumBy, schema, layout, Function.comp_def] using inv
    · contradiction
  · rintro ⟨rows, n, ⟨book, total⟩, eq⟩
    change (accounts c).read s = .ok (some rows) at book
    change (supply c).read s = .ok (some n) at total
    unfold Reconciled decode
    rw [book, total]
    refine ⟨_, rfl, ?_, ?_⟩
    · simpa [SrblInvariant.invariant, SrblInvariant.projectRows, project,
        sum, SorobanLean.SDK.Map.sumBy, schema, layout, Function.comp_def] using eq
    · unfold SrblInvariant.validProjection SrblInvariant.projectRows List.Nodup
      rw [List.pairwise_map, List.pairwise_map]
      apply rows.property.2.imp
      intro a b lt same
      have keys : a.1 = b.1 := inj _ _ same
      simp [keys] at lt

/-- Abstract edits only. Each Rust mutator still requires a simulation proof. -/
theorem edit_history (inj : ∀ a b, id a = id b → a = b)
    (good : Reconciled c id s) (requests : List (List (Edit Address Position))) :
    let last := requests.foldl (attempt schema (layout c)) s
    Reconciled c id last ∧ UnrelatedUnchanged schema (layout c) s last ∧
    ∀ pre post, (supply c).read s = .ok (some pre) →
      (supply c).read last = .ok (some post) →
      post.toInt - pre.toInt = ((receipts schema (layout c) s requests).map accounted).sum := by
  obtain ⟨ok, rest⟩ := SorobanLean.SDK.SupplyLedger.history schema (layout c)
    ((reconciliation_iff c id s inj).mp good) requests
  exact ⟨(reconciliation_iff c id _ inj).mpr ok, rest⟩

theorem decode_frame (same : t.store = s.store) : decode c id t = decode c id s := by
  unfold decode
  have preserve {K V : Type} (cell : Cell K V) : cell.read t = cell.read s :=
    ledgerGet_congr_slot _ _ _ _ _ _ _ (by rw [same])
  rw [preserve (accounts c), preserve (supply c)]

theorem initialization (ok : runTx (ResetProof.RecordBinding.@RESET@ c) s = (.ok (), t)) :
    decode c id t = some SrblInvariant.emptyBook ∧ Reconciled c id t := by
  have ran : (ResetProof.RecordBinding.@RESET@ c).run s = (.ok (), t) := by
    unfold runTx at ok
    split at ok
    · cases ok; assumption
    · cases ok
  obtain ⟨read, zero, _⟩ := ResetProof.RecordBinding.effect c s t ran
  have exactBook : decode c id t = some SrblInvariant.emptyBook := by
    unfold decode accounts supply
    rw [read, zero]
    rfl
  exact ⟨exactBook, SrblInvariant.emptyBook, exactBook, SrblInvariant.empty_conserves⟩

theorem read_after_initialize (k : Address)
    (ok : runTx (ResetProof.RecordBinding.@RESET@ c) s = (.ok (), t)) :
    runTx (LookupProof.RecordBinding.@READ@ c k) t = (.ok none, t) := by
  have ran : (ResetProof.RecordBinding.@RESET@ c).run s = (.ok (), t) := by
    unfold runTx at ok
    split at ok
    · cases ok; assumption
    · cases ok
  have read := (ResetProof.RecordBinding.effect c s t ran).1
  change (LookupProof.RecordBinding.book c LookupProof.RecordBinding.@KEY@.@MAPKEY@).read t =
    .ok (some ResetProof.RecordBinding.emptyBook) at read
  unfold runTx
  rw [LookupProof.RecordBinding.lookup, read]
  rfl

theorem writable_initialize
    (wa : Storage.enforce c.storage (accounts c).slot .readWrite = .ok ())
    (ws : Storage.enforce c.storage (supply c).slot .readWrite = .ok ()) :
    ∃ last, runTx (ResetProof.RecordBinding.@RESET@ c) s = (.ok (), last) ∧
      Reconciled c id last ∧
      ∀ k, runTx (LookupProof.RecordBinding.@READ@ c k) last = (.ok none, last) := by
  let mid := (accounts c).written s ResetProof.RecordBinding.emptyBook
  let last := (supply c).written mid 0
  have a : ((accounts c).set ResetProof.RecordBinding.emptyBook).run s = (.ok (), mid) :=
    (accounts c).set_exact.mpr ⟨rfl, wa, rfl⟩
  have b : ((supply c).set 0).run mid = (.ok (), last) :=
    (supply c).set_exact.mpr ⟨rfl, ws, rfl⟩
  have ran : (ResetProof.RecordBinding.@RESET@ c).run s = (.ok (), last) := by
    rw [ResetProof.RecordBinding.transition, Cell.bind_run]
    unfold accounts at a
    rw [a]
    exact b
  have run : runTx (ResetProof.RecordBinding.@RESET@ c) s = (.ok (), last) := by
    unfold runTx
    rw [ran]
  exact ⟨last, run, (initialization c id s last run).2, fun k => read_after_initialize c s last k run⟩

theorem init_rollback (e : HostError)
    (err : runTx (ResetProof.RecordBinding.@RESET@ c) s = (.error e, t)) :
    decode c id t = decode c id s :=
  decode_frame c id s t (ResetProof.RecordBinding.rollback c s t e err).1

theorem read_unchanged (k : Address) :
    decode c id (runTx (LookupProof.RecordBinding.@READ@ c k) s).2 = decode c id s := by
  apply decode_frame
  unfold runTx
  rw [LookupProof.RecordBinding.lookup]
  split
  · rename_i h
    exact congrArg (fun p => p.2.store) h.symm
  · rfl

inductive Request where
  | resetBook
  | lookup (k : Address)

def nextState (ctx : Context) (a : State) : Request → State
  | .resetBook => (runTx (ResetProof.RecordBinding.@RESET@ ctx) a).2
  | .lookup k => (runTx (LookupProof.RecordBinding.@READ@ ctx k) a).2

theorem preserve (req : Request) (good : Reconciled c id s) : Reconciled c id (nextState c s req) := by
  cases req with
  | lookup k =>
    unfold Reconciled nextState
    rw [read_unchanged]
    exact good
  | resetBook =>
    unfold nextState
    cases h : runTx (ResetProof.RecordBinding.@RESET@ c) s with
    | mk outcome last =>
      cases outcome with
      | error e =>
        change Reconciled c id last
        unfold Reconciled
        rw [init_rollback c id s last e h]
        exact good
      | ok v =>
        cases v
        exact (initialization c id s last h).2

theorem history (requests : List Request) (good : Reconciled c id s) :
    Reconciled c id (requests.foldl (nextState c) s) := by
  induction requests generalizing s with
  | nil => exact good
  | cons r rs ih => exact ih _ (preserve c id s r good)

theorem initialized_history (requests : List Request)
    (ok : runTx (ResetProof.RecordBinding.@RESET@ c) s = (.ok (), t)) :
    Reconciled c id (requests.foldl (nextState c) t) :=
  history c id t requests (initialization c id s t ok).2

end SupplyBinding
"""
