"""Generate dispatch and search decisions only after traversing every symbolic case."""
from project_compare import BODIES, PAYLOADS, PRIMITIVES, TAGS, ORD, evaluate, require
from binary_loop import branches


def select(rows):
    # The longest trace is the all-equal case. Check prefix termination,
    # propagation and operand order in every branch against that trace.
    fields = max((r["events"] for r in rows), key=len)
    if not fields:
        outcome, = {r["result"] for r in rows}
        require(outcome in (*ORD, "unsupported"), "unknown tag outcome")
        return ".invalid" if outcome == "unsupported" else ".fixed ." + outcome
    require(len(fields) == len(set(fields)), "repeated payload comparison")
    for row in rows:
        called = []
        result = "eq"
        for field in fields:
            called.append(field)
            result = row["decisions"][field]
            if result == "error":
                result = field + " error"
            if result != "eq":
                break
        require(called == row["events"] and result == row["result"], "nonlexicographic comparator")
    return ".payload [" + ", ".join("." + f for f in fields) + "]"


def generate(doc):
    program = evaluate(doc)
    loop = branches(doc)
    visited = set().union(*(r["visited"] for r in program))
    require(visited == BODIES | set(PAYLOADS) | set(PRIMITIVES), "unexpected comparator closure")
    for r in program:
        if r["prior"]:
            require(not r["events"] and r["result"] == "prior", "lost earlier error")
    actual_tags = doc["translated"]["type_decls"][15]["kind"]["Enum"]
    require(tuple(v["name"] for v in actual_tags) == TAGS, "changed ledger variants")
    clauses = []
    for i, a in enumerate(TAGS):
        for j, b in enumerate(TAGS):
            rows = [r for r in program if not r["prior"] and r["a"] == i and r["b"] == j]
            clauses.append(f"  | .{a}, .{b} => {select(rows)}")
    output = """import SearchProof
namespace SorobanUniversal.LedgerAccess.Compare
open SorobanLean.Host

inductive Tag where
""" + "".join("  | " + tag + "\n" for tag in TAGS) + """  deriving DecidableEq, Repr
inductive Part where
""" + "".join("  | " + p + "\n" for p in PAYLOADS.values()) + """  deriving DecidableEq, Repr
inductive Rule where
  | invalid
  | fixed (order : Ordering)
  | payload (parts : List Part)
  deriving DecidableEq, Repr

def dispatch : Tag → Tag → Rule
""" + "\n".join(clauses) + """

abbrev StateResult (S : Type) := Except HostError Ordering × S
abbrev FieldCmp (S : Type) := Part → S → StateResult S

def compareParts {S : Type} (fields : FieldCmp S) : List Part → S → StateResult S
  | [], s => (.ok .eq, s)
  | p :: ps, s =>
    let step := fields p s
    match step.1 with
    | .ok .eq => compareParts fields ps step.2
    | _ => step

def probe {S : Type} (a b : Tag) (fields : FieldCmp S) (s : S) : StateResult S :=
  match dispatch a b with
  | .invalid => (.error (.hostError 3 7), s)
  | .fixed order => (.ok order, s)
  | .payload parts => compareParts fields parts s

inductive Step where
  | found (position : Nat)
  | missing (insertion : Nat)
  | next (left right size : Nat)

def branch (left right size : Nat) : Ordering → Step
""" + "".join(f'  | .{r["order"]} => .{r["result"]}\n' for r in loop[1:]) + """
def stopped (left : Nat) : Step := .""" + loop[0]["result"] + """

abbrev SearchResult (S : Type) := Except HostError (Option Nat) × S

def execute {S : Type} (test : Nat → S → StateResult S) :
    Nat → Nat → Nat → Nat → S → SearchResult S
  | 0, _, _, _, s => (.error (.hostError 2 7), s)
  | fuel + 1, left, right, size, s =>
    if left < right then
      let result := test (left + size / 2) s
      match result.1 with
      | .error e => (.error e, result.2)
      | .ok order =>
        match branch left right size order with
        | .found i => (.ok (some i), result.2)
        | .missing _ => (.ok none, result.2)
        | .next l r n => execute test fuel l r n result.2
    else
      match stopped left with
      | .missing _ => (.ok none, s)
      | _ => (.error (.hostError 2 7), s)
end SorobanUniversal.LedgerAccess.Compare
"""
    return output, program, loop
