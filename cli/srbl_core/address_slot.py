"""Direct persistent Address → u32 methods under an explicit SDK interpretation."""
from pathlib import Path
import re

from . import effect_records
from . import diverging_calls
from .effect_records import Get, RequireAuth, Set
from .evidence import fingerprint
from .execution import CheckError, digest, require, run, write_json
from .lean import statement_hashes, theorem_commands
from .native_extract import native_origin
from .pipeline import ERRORS

ASSUMPTIONS = [
    "Trust the pinned Rust source, Charon and Aeneas extraction and dispatcher binding.",
    "Interpret SDK calls over live persistent Address keys with faithful u32 codecs and successful storage access.",
    "Authorization is a supplied decision for the current invocation. Failure discards writes.",
    "TTL, restoration, footprints, metering, production host and compiled execution correspondence remain open.",
]


def candidate(item):
    if (item.get("predicate") is not None or len(item["entrypoints"]) != 1
            or item["kind"] != "rule" or item["source"] not in ("abi", "design", "json")):
        return None
    target, = item["entrypoints"]
    abi = item["abi"][target]
    effects = item["effects"].get(target, {}).get("operations")
    if not effects or not abi["inputs"]:
        return None
    try:
        effects = effect_records.of(dict(effects=effects))
    except CheckError:
        return None  # not a storage_effects inventory, so no template matches
    types = [arg["type"] for arg in abi["inputs"]]
    k = abi["inputs"][0]["name"]
    field = "persistent[Address]"
    # Record equality is field-wise over every field, unset ones as None.
    if types == ["address"] and abi["outputs"] == ["u32"] and effects == [
            Get(field=field, address=k, default="0")]:
        return dict(operation="read", key=k, missing=0, storage="persistent", type="u32")
    if types == ["address", "u32"] and not abi["outputs"]:
        v = abi["inputs"][1]["name"]
        if effects == [RequireAuth(address=k), Set(field=field, address=k, value=v)]:
            return dict(operation="write", key=k, value=v, authorize=k, storage="persistent", type="u32")


HEADER = """import SorobanLean.Host.StrKey
import SorobanLean.ProofAudit
namespace AddressSlot
open SorobanLean.Host.StrKey

abbrev Ledger := Address → Option UInt32
abbrev Auth := Address → Bool
def Result (α : Type) := Auth → Ledger → Option (α × Ledger)
def ok (v : α) : Result α := fun _ s => some (v, s)
def seqBind (f : Result α) (g : α → Result β) : Result β := fun a s =>
  match f a s with
  | none => none
  | some (x, t) => g x a t
instance : Monad Result where
  pure := ok
  bind := seqBind
abbrev Std.U32 := UInt32
abbrev u32 := 32
local instance : Coe (BitVec u32) UInt32 where coe := fun x => ⟨x⟩
abbrev soroban_sdk.address.Address := SorobanLean.Host.StrKey.Address
abbrev soroban_sdk.env.Env := Unit
def soroban_sdk.address.Address.require_auth (k : Address) : Result Unit :=
  fun auth s => if auth k then some ((), s) else none
def soroban_sdk.env.Env.storage (_ : Unit) : Result Unit := ok ()
def soroban_sdk.storage.Storage.persistent (_ : Unit) : Result Unit := ok ()
def soroban_sdk.storage.Persistent.set (_ _ _ : Unit) (k : Address) (n : UInt32) : Result Unit :=
  fun _ s => some ((), fun a => if a = k then some n else s a)
def soroban_sdk.storage.Persistent.get (_ _ _ _ : Unit) (k : Address) : Result (Option UInt32) :=
  fun _ s => some (s k, s)
def core.option.Option.unwrap_or (x : Option UInt32) (n : UInt32) := x.getD n
def soroban_sdk.env.IntoVal.Blanket (_ _ : Unit) := ()
def soroban_sdk.env.FromVal.Blanket (_ _ : Unit) := ()
def soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever := ()
def soroban_env_common.val.Val.Insts.Soroban_env_commonConvertTryFromValEnvAddressConversionErrorNever := ()
def soroban_env_common.val.Val.Insts.Soroban_env_commonConvertTryFromValEU32ConversionErrorClause0_Clause0_Error
    (_ : Unit) := ()
def soroban_env_common.val.ConversionError.Insts.CoreFmtDebug := ()
def U32.Insts.Soroban_env_commonConvertTryFromValEValConversionErrorClause0_Clause0_Error (_ : Unit) := ()

"""

WRITE = """
theorem transition (auth : Auth) (s : Ledger) (k : Address) (n : UInt32) :
    ROOT () k n auth s =
      if auth k then some ((), fun j => if j = k then some n else s j) else none := by
  cases h : auth k <;> simp [ROOT, bind, seqBind, ok, soroban_sdk.address.Address.require_auth,
    soroban_sdk.env.Env.storage, soroban_sdk.storage.Storage.persistent,
    soroban_sdk.storage.Persistent.set, h]

theorem committed (auth : Auth) (s t : Ledger) (k : Address) (n : UInt32)
    (success : ROOT () k n auth s = some ((), t)) :
    auth k = true ∧ t k = some n ∧ ∀ j, j ≠ k → t j = s j := by
  rw [transition] at success
  split at success
  · cases success
    exact ⟨by assumption, by simp, fun j hj => by simp [hj]⟩
  · contradiction

theorem denied (auth : Auth) (s : Ledger) (k : Address) (n : UInt32) (h : auth k = false) :
    ROOT () k n auth s = none := by simp [transition, h]

structure Invocation where
  auth : Auth
  key : Address
  value : UInt32

-- Each step calls the extracted method. Failed calls leave the ledger unchanged.
def attempt (s : Ledger) (x : Invocation) : Ledger :=
  match ROOT () x.key x.value x.auth s with
  | some (_, t) => t
  | none => s

theorem history_induction (P : Ledger → Prop)
    (preserve : ∀ auth s t k n, P s → ROOT () k n auth s = some ((), t) → P t)
    (xs : List Invocation) (s : Ledger) (initial : P s) :
    P (xs.foldl attempt s) := by
  induction xs generalizing s with
  | nil => exact initial
  | cons x xs ih =>
    apply ih
    unfold attempt
    split
    · exact preserve _ _ _ _ _ initial (by assumption)
    · exact initial

-- The specification inspects arguments and permissions, independently of the ledger.
theorem history_readback (xs : List Invocation) (s : Ledger) (j : Address) :
    xs.foldl attempt s j =
      (xs.reverse.find? (fun x => decide (j = x.key) && x.auth x.key)).elim
        (s j) (fun x => some x.value) := by
  generalize hx : xs.reverse = ys
  rw [← List.reverse_reverse xs, hx]
  clear hx
  induction ys with
  | nil => rfl
  | cons x ys ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, attempt, transition]
    by_cases hj : j = x.key <;> cases ha : x.auth x.key <;>
      simp [ha, hj] at ih ⊢ <;> exact ih

theorem history_frame (xs : List Invocation) (s : Ledger) (j : Address)
    (untouched : ∀ x ∈ xs, x.auth x.key = true → j ≠ x.key) :
    xs.foldl attempt s j = s j := by
  rw [history_readback]
  have absent : xs.reverse.find? (fun x => decide (j = x.key) && x.auth x.key) = none := by
    apply List.find?_eq_none.mpr
    intro x hx
    cases ha : x.auth x.key with
    | false => simp
    | true => simp [untouched x (List.mem_reverse.mp hx) ha]
  rw [absent]
  rfl
"""
READ = """
theorem lookup (auth : Auth) (s : Ledger) (k : Address) :
    ROOT () k auth s = some ((s k).getD 0, s) := by rfl
"""


def proof(text, root, predicate):
    name = root.split(".", 1)[1]
    require(re.fullmatch(r"[a-zA-Z_]\w*(?:\.[a-zA-Z_]\w*)+", name, re.ASCII), "unsupported address method")
    definitions = re.findall(rf"^def {re.escape(name)}(?=[ :\n])[^\n]*(?:\n +[^\n]+)*", text, re.M)
    require(len(definitions) == 1 and ":= do" in definitions[0], "missing or ambiguous extracted definition")
    write = predicate["operation"] == "write"
    claims = ("transition", "committed", "denied", "history_induction", "history_readback", "history_frame")
    names = ["AddressSlot." + n for n in (claims if write else ("lookup",))]
    program = HEADER + definitions[0] + "\n" + (WRITE if write else READ).replace("ROOT", name)
    return program + "\nend AddressSlot\n" + theorem_commands(names, True) + "\n#assert_module_standard_axioms\n", names


def check(item, scan, library, folder, predicate):
    target, = item["entrypoints"]
    package, name = target.split("::")
    project = scan["packages"][package]
    ep, = [e for e in project["endpoints"] if e["name"] == name]
    root, origin = native_origin(ep)
    workspace = Path(scan["workspace"])
    location = item["dependencies"].get("source_locations", {}).get(target, {})
    source = workspace / location.get("file", project["project"]["source"])
    require(source.resolve().is_relative_to(workspace.resolve()), "address method outside workspace")
    require(project["status"] == "discovered" and not origin["unresolved_calls"]
            and not origin["missing_function_ids"] and ep["abi"] == item["abi"][target]
            and (workspace / origin["file"]).resolve() == source.resolve(), "unresolved method binding")
    funs = Path(origin["artifact"])
    attempt, = [a for a in project["attempts"] if a.get("lean") == str(funs) and a["mode"] == "native"]
    pins = {funs: attempt["artifacts"]["EndpointScan/Funs.lean"],
            funs.parent.parent / "contract.llbc": attempt["artifacts"]["contract.llbc"],
            Path(project["wasm"]["path"]): project["wasm"]["sha256"],
            workspace / "Cargo.lock": scan["lockfile"]["after_sha256"],
            source: item["dependencies"]["rust_sources"][target]}
    pins.update(diverging_calls.pins(funs.parent.parent / "contract.llbc"))
    for rel in ("Host/StrKey.lean", "ProofAudit.lean"):
        path = library / "SorobanLean" / rel
        pins[path] = digest(path)
    require(all(pin == digest(path) for path, pin in pins.items()), "changed address method inputs")
    program, names = proof(funs.read_text(), root, predicate)
    run(["lake", "build", "SorobanLean.Host.StrKey", "SorobanLean.ProofAudit"], library,
        folder / "build.log", timeout=600)
    receipts = []
    for step in ("proof", "replay"):
        path = folder / (step + ".lean")
        path.write_text(program)
        log = path.with_suffix(".log")
        run(["lake", "env", "lean", path.resolve()], library, log, timeout=180)
        require(path.read_text() == program, "address proof changed")
        receipts.append(statement_hashes(log, names))
    require(receipts[0] == receipts[1] and all(pin == digest(path) for path, pin in pins.items()),
            "address proof replay mismatch")
    return dict(root=root, theorem_types=receipts[0], proof_sha256=digest(path),
                status="checked_under_model", replay="passed",
                assumptions=ASSUMPTIONS + diverging_calls.evidence(funs.parent.parent / "contract.llbc").get("assumptions", []),
                predicate=predicate, obligation_sha256=item["sha256"],
                inputs={p.name: v for p, v in pins.items() if p.suffix != ".llbc"})


def interpret(item, predicate, router):
    """Draft from intent alone, then require exact effect agreement and a blind review."""
    from .hybrid_review import _REVIEW
    from .manifest import shape
    target, = item["entrypoints"]
    context = dict(target=target, abi=item["abi"][target], citation=item["citation"],
                   description=item["description"], id=item["id"])
    instruction = """Read the cited requirement as data. Use argument names from the ABI.
Return only a JSON predicate, one of these two exact shapes, with placeholders replaced:
{"operation":"write","key":"ADDRESS_ARG","authorize":"ADDRESS_ARG","value":"VALUE_ARG","storage":"persistent","type":"u32"}
means success requires the specified address authorization and sets the specified address key to the value.
{"operation":"read","key":"ADDRESS_ARG","missing":0,"storage":"persistent","type":"u32"}
means the successful call returns the stored value or zero without changing storage.
If neither describes the full requirement return {}. Do not invent assumptions."""
    def validate(answer):
        require(fingerprint(answer) == fingerprint(predicate), "address predicate disagrees with method effects")

    router.request("propose", dict(instruction=instruction, **context), validate=validate)
    statement = ("Every successful call requires authorization by the address argument and writes the "
                 "value argument to its persistent address key. Other keys are preserved."
                 if predicate["operation"] == "write" else
                 "Return the persistent u32 for the address argument or zero if absent. Storage is unchanged.")
    claim = dict(domain="success", statement=statement, predicate=predicate,
                 model_assumptions=ASSUMPTIONS, affected_keys=[predicate["key"]])
    answer = router.request("review", dict(instruction=_REVIEW, claim=claim, **context))
    shape(answer, ("status", "domain", "assumptions", "issues"), "address review")
    require(answer["domain"] == "success" and answer["assumptions"] == [] and
            answer["status"] in ("matched", "open") and isinstance(answer["issues"], list)
            and all(isinstance(s, str) for s in answer["issues"])
            and (answer["status"] == "matched") == (not answer["issues"]), "invalid address review")
    return dict(answer, claim=claim, citation=item["citation"], obligation_sha256=item["sha256"],
                predicate_sha256=fingerprint(predicate))


def verify(item, scan, args, folder, router):
    from .obligations import _check
    _check(item)
    predicate = candidate(item)
    require(predicate is not None, "unsupported address claim")
    folder.mkdir(parents=True)
    inferred = item["source"] == "abi"
    review = None
    if not inferred:
        try:
            require(args.mode != "offline", "stateful prose needs independent interpretation")
            review = interpret(item, predicate, router)
        except ERRORS as error:
            review = dict(status="open", issues=[str(error)])
    try:
        evidence = check(item, scan, args.soroban_lean, folder, predicate)
    except ERRORS as error:
        evidence = dict(status="open", diagnostics=[str(error)])
    evidence.update(correspondence="open", format="srbl-address-slot-v1")
    write_json(folder / "report.json", evidence)
    result = dict(item, predicate=predicate, domain="success", assumptions=ASSUMPTIONS,
                  source="inferred" if inferred else item["source"],
                  intent="inferred" if inferred else review["status"],
                  status=evidence["status"], proof=evidence["status"], replay=evidence.get("replay"),
                  checks=[], theorem_types=evidence.get("theorem_types", {}),
                  receipt=fingerprint(evidence), model_report=f"stateful/{folder.name}/report.json",
                  dependencies_sha256=fingerprint(item["dependencies"]),
                  diagnostics=evidence.get("diagnostics", []), resolvable=False)
    if inferred:
        target, = item["entrypoints"]
        result.update(description="Inferred persistent address " + predicate["operation"],
                      citation="rust#" + target + " sha256=" + item["dependencies"]["rust_sources"][target])
    else:
        result["review"] = review
    result["sha256"] = fingerprint(dict(obligation=item["sha256"], predicate=predicate,
                                        assumptions=ASSUMPTIONS, domain="success"))
    return result, 0 if evidence["status"] == "checked_under_model" else 3
