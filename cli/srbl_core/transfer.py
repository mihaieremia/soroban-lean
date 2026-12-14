"""Check an extracted, address-keyed two-account transfer under explicit SDK semantics.

Run with python -m srbl_core.transfer --workspace DIR --out NEW_DIR. The
effect parser is a scope filter. Proofs use the generated Aeneas definitions
verbatim in a stateful interpretation, with all SDK assumptions reported.
"""
from argparse import ArgumentParser, Namespace
import json
import os
from pathlib import Path
import re

from . import diverging_calls
from .demo import new_run, offline
from .evidence import fingerprint
from .execution import CheckError, digest, require, run, write_json
from .infer import _Unsupported, _tokens, method_parser
from .lean import statement_hashes, theorem_commands
from .native_extract import native_origin
from .pipeline import ERRORS
from .scan import scan_workspace

THEOREMS = ["SorobanLean.Host.Transfer.Interpretation." + name
            for name in ("extracted", "effects", "denied", "rejected", "total_preserved",
                         "history_total", "history_frame")]
ASSUMPTIONS = [
    "Trusted Cargo workspace, Charon and Aeneas extraction, dispatcher and source binding.",
    "Interpret the generated definitions with Transfer.Interpretation and its stateful Result.",
    "Live persistent balances use faithful Address and u64 codecs. Missing keys read as zero.",
    "Authorization and the unit-returning check hook are supplied outcomes. The hook sees the "
    "staged balances and cannot write the caller's balances.",
    "The enclosing frame discards failed writes. Footprints, TTL, restoration, budgets, "
    "host error codes, VM execution and compiled Wasm equivalence remain open.",
]


def derive(source: str, abi: dict) -> dict:
    """Require the complete body and all arguments. No semantic credit from syntax."""
    args = abi["inputs"]
    require([a["type"] for a in args] == ["address", "address", "u64", "address"]
            and abi["outputs"] == [], "expected two addresses, amount and hook returning unit")
    sender, receiver, amount, hook = [a["name"] for a in args]
    try:
        p = method_parser(source, abi["name"])
        p.expect("(")
        env = p.name()
        names = {sender, receiver, amount, hook, env}
        require(len(names) == 5, "duplicate transfer argument")

        def consume(fragment):
            p.expect(*_tokens(fragment))

        def binding():
            p.expect("let")
            name = p.name()
            require(name not in names, "shadowed transfer binding")
            names.add(name)
            return name

        consume(f""": Env, {sender}: Address, {receiver}: Address, {amount}: u64, {hook}: Address) {{
            {sender}.require_auth();
            assert!({sender} != {receiver});""")
        store = binding()
        consume(f"= {env}.storage().persistent();")
        debit = binding()
        consume(f": u64 = {store}.get(&{sender}).unwrap_or(0);")
        credit = binding()
        consume(f": u64 = {store}.get(&{receiver}).unwrap_or(0);")
        new_debit = binding()
        consume(f"= {debit}.checked_sub({amount}).unwrap();")
        new_credit = binding()
        consume(f"= {credit}.checked_add({amount}).unwrap();")
        consume(f"""{store}.set(&{sender}, &{new_debit});
            {store}.set(&{receiver}, &{new_credit});
            {env}.invoke_contract::<()>(&{hook}, &symbol_short!("check"), vec![&{env}]);
        }}""")
    except _Unsupported as exc:
        raise CheckError("unsupported transfer method or operands") from exc
    # The tokenizer intentionally erases string literals. The generated SYMBOL
    # definition is checked before interpreting the hook as 'check'.
    return dict(authorize=sender, distinct=[sender, receiver], durability="persistent",
                reads=[sender, receiver], missing=0, amount=amount,
                writes=[dict(key=sender, operation="checked_sub"), dict(key=receiver, operation="checked_add")],
                hook=hook)


def _body(lean: str, name: str) -> str:
    """Select only the two declarations, preserving their exact bodies."""
    require(re.fullmatch(r"[a-zA-Z_]\w*(?:\.[a-zA-Z_]\w*)+", name, re.ASCII), "unsupported transfer root")
    declarations = []
    for suffix in (".SYMBOL", ""):
        pattern = rf"^def {re.escape(name + suffix)}(?=[ :\n])[^\n]*(?:\n +[^\n]+)*"
        matches = re.findall(pattern, lean, re.M)
        require(len(matches) == 1, "expected unique transfer and symbol definitions")
        declarations.extend(matches)
    symbol, method = declarations
    require(symbol.endswith('soroban_sdk.symbol.Symbol.short (toStr "check")'),
            "expected the check hook symbol")
    require(":= do" in method and method.count("soroban_sdk.storage.Persistent.set ") == 2
            and method.count("soroban_sdk.env.Env.invoke_contract") == 1,
            "incomplete transfer definition")
    return symbol + "\n\n" + method + "\n"


def _proof(body: str, name: str) -> str:
    header = """import SorobanLean.Host.Transfer
namespace SorobanLean.Host.Transfer
open StrKey
namespace Interpretation
local instance : Coe (BitVec u64) UInt64 where coe := fun x => ⟨x⟩

"""
    claim = """
theorem extracted (ctx : Context) (s : Balances) (a b : Address) (n : UInt64) (hook : Address) :
    discardValue (Transfer.transfer () a b n hook) ctx s =
      execute s a b n (ctx.authorized a) (ctx.invoke hook "check") := by
  simp only [Transfer.transfer, discardValue, bind, seqBind, ret,
    soroban_sdk.address.Address.require_auth, core.cmp.PartialEq.ne.trait_default, massert,
    soroban_sdk.env.Env.storage, soroban_sdk.storage.Storage.persistent,
    soroban_sdk.storage.Persistent.get, lift, core.option.Option.unwrap_or,
    U64.checked_sub, U64.checked_add, core.option.Option.unwrap, soroban_sdk.storage.Persistent.set,
    Transfer.transfer.SYMBOL, soroban_sdk.symbol.Symbol.short, soroban_sdk.vec.Vec.new,
    soroban_sdk.env.Env.invoke_contract, toStr, execute, next, balance]
  by_cases h : ctx.authorized a = true
  · simp [h]
    by_cases hab : a = b
    · simp [hab]
    · by_cases insufficient : ((s a).getD 0).toNat < n.toNat
      · simp [hab, insufficient]
      · by_cases fits : ((s b).getD 0).toNat + n.toNat < 18446744073709551616
        · simp [hab, insufficient, fits]
          unfold writePair
          generalize ctx.invoke hook "check" _ = accepted
          cases accepted <;> rfl
        · simp [hab, insufficient, fits]
  · simp [h]

variable {ctx : Context} {s t : Balances} {a b k hook : Address} {n : UInt64}

theorem effects (ok : discardValue (Transfer.transfer () a b n hook) ctx s = .ok t) :
    ctx.authorized a = true ∧ ctx.invoke hook "check" t = true ∧
    (balance t a).toNat + n.toNat = (balance s a).toNat ∧
    (balance t b).toNat = (balance s b).toNat + n.toNat ∧
    (balance t a).toNat + (balance t b).toNat =
      (balance s a).toNat + (balance s b).toNat ∧
    ∀ k, k ≠ a → k ≠ b → t k = s k := by
  rw [extracted] at ok
  have auth := execute_ok_iff.mp ok
  exact ⟨auth.1, auth.2.1, (changes ok).1, (changes ok).2,
         conservation ok, fun _ => frame ok⟩

theorem denied (h : ctx.authorized a = false) :
    discardValue (Transfer.transfer () a b n hook) ctx s = .error .denied ∧
    commit s (discardValue (Transfer.transfer () a b n hook) ctx s) = s := by
  rw [extracted, h, unauthorized]
  exact ⟨rfl, rfl⟩

theorem rejected {x y : UInt64} (h : ctx.authorized a = true)
    (pre : next s a b n = .ok (x, y))
    (reject : ctx.invoke hook "check" (writePair s a b x y) = false) :
    discardValue (Transfer.transfer () a b n hook) ctx s = .error .hookFailed ∧
    commit s (discardValue (Transfer.transfer () a b n hook) ctx s) = s := by
  rw [extracted, h]
  exact rejected_hook pre reject

theorem total_preserved (keys : List Address) (paired : keys.count a = keys.count b) :
    total (commit s (discardValue (Transfer.transfer () a b n hook) ctx s)) keys = total s keys := by
  rw [extracted]
  exact total_conservation _ _ _ _ _ _ keys paired

structure Request where
  context : Context
  sender : Address
  recipient : Address
  amount : UInt64
  hookAddress : Address

def attempt (ledger : Balances) (r : Request) : Balances :=
  commit ledger (discardValue
    (Transfer.transfer () r.sender r.recipient r.amount r.hookAddress) r.context ledger)

theorem history_total (xs : List Request) (initial : Balances) (keys : List Address)
    (paired : ∀ r ∈ xs, keys.count r.sender = keys.count r.recipient) :
    total (xs.foldl attempt initial) keys = total initial keys := by
  induction xs generalizing initial with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldl_cons, ih _ (fun x hx => paired x (List.mem_cons_of_mem _ hx))]
    exact total_preserved keys (paired r (by simp))

theorem history_frame (xs : List Request) (initial : Balances) (q : Address)
    (away : ∀ r ∈ xs, q ≠ r.sender ∧ q ≠ r.recipient) :
    xs.foldl attempt initial q = initial q := by
  induction xs generalizing initial with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldl_cons, ih _ (fun x hx => away x (List.mem_cons_of_mem _ hx))]
    obtain ⟨left, right⟩ := away r (by simp)
    unfold attempt
    rw [extracted]
    cases h : execute initial r.sender r.recipient r.amount
        (r.context.authorized r.sender) (r.context.invoke r.hookAddress "check") with
    | error _ => rfl
    | ok _ => exact frame h left right

end Interpretation
end SorobanLean.Host.Transfer
"""
    return (header + body + claim.replace("Transfer.transfer", name)
            + theorem_commands(THEOREMS, True) + "\n#assert_module_standard_axioms\n")


def check(scan: dict, library: Path, out: Path, package=None, endpoint="transfer") -> dict:
    """Bind the proof to an in-process fresh scan. The caller pins workspace inputs."""
    require(scan["status"] == "completed", "need a complete native scan")
    packages = scan["packages"]
    if package is None:
        require(len(packages) == 1, "select a package")
        package = next(iter(packages))
    project = packages[package]
    methods = [ep for ep in project["endpoints"] if ep["name"] == endpoint]
    require(project["status"] == "discovered" and len(methods) == 1, "missing or ambiguous transfer")
    ep = methods[0]
    root, origin = native_origin(ep)
    workspace = Path(scan["workspace"])
    from .source_resolution import resolve
    method = resolve(dict(scan, packages={package: project}))[package + "::" + endpoint]
    require(method["status"] == "resolved", "unresolved transfer method")
    source = workspace / method["file"]
    require(ep["abi"]["name"] == endpoint and not origin["unresolved_calls"]
            and not origin["missing_function_ids"]
            and (workspace / origin["file"]).resolve() == source.resolve(), "unresolved transfer origin")
    funs = Path(origin["artifact"])
    llbc = funs.parent.parent / "contract.llbc"
    attempts = [a for a in project["attempts"] if a.get("lean") == str(funs) and a["mode"] == "native"]
    require(len(attempts) == 1, "missing native extraction artifacts")
    artifacts = attempts[0]["artifacts"]
    pins = {funs: artifacts["EndpointScan/Funs.lean"], llbc: artifacts["contract.llbc"],
            Path(project["wasm"]["path"]): project["wasm"]["sha256"],
            workspace / "Cargo.lock": scan["lockfile"]["before_sha256"], source: method["source_sha256"]}
    pins.update(diverging_calls.pins(llbc))
    template = library / "tests/transfer/HostBridge.lean"
    pins[template] = digest(template)
    for file in ("Host/Transfer.lean", "Host/TransferFrame.lean", "Host/StrKey.lean", "ProofAudit.lean"):
        model = library / "SorobanLean" / file
        pins[model] = digest(model)
    require(all(pin == digest(path) for path, pin in pins.items()), "changed scan artifact")
    # The raw Charon digest in the scan includes the fresh output directory.
    # Normalize only that checked path for comparison across independent runs.
    data = json.loads(llbc.read_bytes())
    options = data["translated"]["options"]
    require(Path(options["dest_file"]).resolve() == llbc.resolve(), "unexpected LLBC output path")
    options["dest_file"] = "contract.llbc"
    inputs = {path.name: pin for path, pin in pins.items() if path != llbc}
    inputs["normalized_llbc"] = fingerprint(data)
    effects = derive(method["source"], ep["abi"])
    name = root.split(".", 1)[1]
    definition = _body(funs.read_text(), name)
    effects["symbol"] = "check"
    proof = _proof(definition, name)
    out.mkdir(parents=True)
    bridge = template.read_text().replace("Transfer.Interpretation.Transfer.transfer",
                                          "Transfer.Interpretation." + name)
    bridge_names = ["TransferBridge.corresponds", "TransferBridge.counter_corresponds"]
    run(["lake", "build", "SorobanLean.Host.TransferFrame"], library, out / "build.log", timeout=600)
    receipts = []
    for step in ("proof", "replay"):
        folder = out / step
        folder.mkdir()
        lean = folder / "TransferProof.lean"
        lean.write_text(proof)
        log = folder / "proof.log"
        run(["lake", "env", "lean", "-R", folder.resolve(), "-o", lean.with_suffix(".olean").resolve(),
             lean.resolve()], library, log, timeout=180)
        frame = folder / "HostBridge.lean"
        frame.write_text(bridge)
        frame_log = folder / "bridge.log"
        run(["lake", "env", "lean", frame.resolve()], library, frame_log,
            env=dict(os.environ, LEAN_PATH=str(folder.resolve())), timeout=180)
        require(frame.read_text() == bridge, "host bridge changed during checking")
        require(lean.read_text() == proof, "proof changed during checking")
        receipts.append({**statement_hashes(log, THEOREMS), **statement_hashes(frame_log, bridge_names)})
    require(receipts[0] == receipts[1], "replay changed theorem statements")
    require(all(pin == digest(path) for path, pin in pins.items()), "changed transfer inputs")
    report = dict(format="srbl-transfer-v1", status="checked_under_model", correspondence="open",
                  package=package, endpoint=endpoint, root=root, span=origin["span"], effects=effects,
                  opaque_callees=origin["opaque_callees"], assumptions=ASSUMPTIONS + diverging_calls.evidence(llbc).get("assumptions", []),
                  inputs=inputs,
                  host_frame=dict(status="checked_under_model", bridge_sha256=digest(frame),
                                  observations=["success", "committed balances"],
                                  requires=["writable typed balances", "hook preserves caller balances"]),
                  proof_sha256=digest(lean), theorem_types=receipts[0], replay="passed", exit_code=0)
    report["sha256"] = fingerprint(report)
    write_json(out / "report.json", report)
    return report


def configure(parser):
    parser.add_argument("--workspace", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--package")
    parser.add_argument("--endpoint", default="transfer")
    parser.add_argument("--library", type=Path, default=Path.cwd())


def verify(args):
    from .automatic import workspace_inputs
    offline()
    out = new_run(args.out)
    library = args.library.resolve()
    try:
        before = workspace_inputs(args.workspace, out)
        scan = scan_workspace(Namespace(workspace=args.workspace, package=[args.package] if args.package else [],
                                        adapter=[], soroban_lean=library, timeout=600, out=out / "scan"))
        require(before == workspace_inputs(args.workspace, out), "workspace changed during scanning")
        result = check(scan, library, out / "binding", args.package, args.endpoint)
        require(before == workspace_inputs(args.workspace, out), "workspace changed during proof")
    except ERRORS as error:
        result = dict(status="blocked", exit_code=3, diagnostics=[str(error)])
    write_json(out / "report.json", result)
    return result


def main():
    parser = ArgumentParser(description=__doc__)
    configure(parser)
    result = verify(parser.parse_args())
    print(json.dumps(result, indent=2))
    return result["exit_code"]


if __name__ == "__main__":
    raise SystemExit(main())
