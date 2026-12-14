"""Conditional Aeneas extraction for Soroban panic terminators.

A terminal SDK call returning Rust Never can leave Aeneas with a Cps.Unit
continuation. Preserve the call (including its arguments and unwind edge)
and append a Panic on the unreachable normal successor. Keep this translation
separate from unmodified scan artifacts and native proof evidence.
"""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import tempfile

from . import diverging_calls
from .evidence import fingerprint
from .execution import CheckError, binaries, digest, require, run


def _objects(value):
    if isinstance(value, list):
        for v in value:
            yield from _objects(v)
    elif isinstance(value, dict):
        yield value
        for v in value.values():
            yield from _objects(v)


def _panic(decl):
    meta = decl["item_meta"]
    parts = meta["name"]
    return (len(parts) == 4 and parts[:2] == [{"Ident": ["soroban_sdk", 0]}, {"Ident": ["env", 0]}]
            and parts[2].get("Impl", {}).get("Ty", {}).get("kind") == "InherentImplBlock"
            and parts[3] == {"Ident": ["panic_with_error", 0]} and meta["is_local"] is False
            and decl["body"] == "Opaque")


def normalize(data):
    """Return a fresh extraction and a reproducible manifest of appended statements."""
    rewritten = deepcopy(data)
    crate = rewritten["translated"]
    decls = crate["fun_decls"]
    ids = {d["def_id"] for d in decls if d and _panic(d)}
    require(len(ids) == 1, "expected one external panic_with_error declaration")
    fn, = ids
    require(decls[fn]["def_id"] == fn and _panic(decls[fn]), "invalid SDK function index")
    never = {o["Value"][0] for o in _objects(crate) if isinstance(o.get("Value"), list)
             and len(o["Value"]) == 2 and o["Value"][1] == "Never"}
    require(len(never) == 1, "expected one interned Never type")
    key, = never
    kinds = ({"Deduplicated": key}, {"Value": [key, "Never"]})
    require(decls[fn]["signature"]["output"] in kinds, "SDK panic must return Never")
    serial = max((o["id"] for o in _objects(crate) if type(o.get("id")) is int), default=0)
    edits = []
    for owner in decls:
        if not owner or not isinstance(owner["body"], dict):
            continue
        tree = owner["body"].get("Structured")
        for block in list(_objects(tree)):
            statements = block.get("statements")
            if not statements:
                continue
            last = statements[-1]
            kind = last["kind"]
            if not isinstance(kind, dict) or "Call" not in kind:
                continue
            call = kind["Call"]
            func = call["call"]["func"]
            if not isinstance(func, dict) or func.get("Regular", {}).get("kind") != {"Fun": fn}:
                continue
            require(call["dest"]["ty"] in kinds, "SDK panic destination is not Never")
            serial += 2
            span = last["span"]
            require("Deduplicated" in span, "expected interned panic location")
            appended = dict(span=span, id=serial - 1, kind=dict(Panic=dict(
                name=[dict(Ident=[x, 0]) for x in ("core", "panicking", "panic")],
                on_unwind=dict(span=span, id=serial, statements=[]))), comments_before=[])
            statements.append(appended)
            edits.append(dict(owner=owner["def_id"], call=last["id"], target=fn, never=key,
                              original_sha256=fingerprint(last), successor_sha256=fingerprint(appended)))
    require(edits, "no terminal diverging SDK call")
    return rewritten, edits


def generate(path, expected_sha256):
    """Regenerate all four modules in isolation from a pinned, unmodified Charon file."""
    path = Path(path)
    # This recovery predates the scan-wide rewrite and normalizes Charon's own output.
    require(diverging_calls.recorded(path) is None,
            "unit recovery needs Charon's unmodified LLBC; this one went through the diverging-call rewrite")
    raw = path.read_bytes()
    require(sha256(raw).hexdigest() == expected_sha256, "changed unit recovery input")
    data, edits = normalize(json.loads(raw))
    with tempfile.TemporaryDirectory(prefix="srbl-unit-") as directory:
        out = Path(directory)
        llbc = out / "contract.llbc"
        llbc.write_text(json.dumps(data, separators=(",", ":")))
        log = out / "aeneas.log"
        try:
            run([binaries()[1], "-abort-on-error", "-backend", "lean", "-use-lean-modules", "false",
                 "-dest", out, "-subdir", "EndpointScan", "-split-files", llbc], out, log, timeout=120)
        except CheckError as error:
            reason = next((s for s in log.read_text(errors="replace").splitlines() if "[Error]" in s),
                          "failed after Never normalization")
            raise CheckError("conditional Aeneas translation: " + reason[-220:]) from error
        files = ("Funs.lean", "Types.lean", "FunsExternal_Template.lean", "TypesExternal_Template.lean")
        modules = {f: (out / "EndpointScan" / f).read_bytes().decode() for f in files}
        bindings = dict(llbc_sha256=expected_sha256, normalized_llbc_sha256=digest(llbc),
                        funs_sha256=sha256(modules["Funs.lean"].encode()).hexdigest(),
                        normalization_sha256=fingerprint(edits), modules_sha256=fingerprint(modules))
    require(digest(path) == expected_sha256, "changed unit recovery source")
    return modules, bindings


def _interface(modules):
    from .blend_proofs import _interface as blend, _FILES
    templates, types, declarations, funs = (modules[name + ".lean"] for name in _FILES)
    handles = []
    for name in ("soroban_sdk.bytes.BytesN", "soroban_sdk.crypto.Hash"):
        signature = f"{name} (N : Std.Usize) : Type"
        if signature in templates:
            templates = templates.replace("axiom " + signature, "")
            handles.append(f"inductive {name} (N : Std.Usize) where | token : Nat → {name} N")
    if "axiom soroban_sdk.iter.UnwrappedIter" in templates:
        handles.append("inductive soroban_sdk.iter.UnwrappedIter (I T E : Type) where "
                       "| token : Nat → soroban_sdk.iter.UnwrappedIter I T E")
    prelude = blend(templates, types, declarations, funs)
    return prelude.replace("def Blend.ten", "\n".join(handles) + "\ndef Blend.ten", 1)


def _deploy(modules):
    prelude = _interface(modules) + """
def Guard.two : Std.U32 := 2#u32
def Guard.sixty : Std.U32 := 60#u32
abbrev Guard.Salt := soroban_sdk.bytes.BytesN 32#usize
"""
    statement = """∀ [host : SDK] (e : soroban_sdk.env.Env) (admin : soroban_sdk.address.Address)
    (n : soroban_sdk.string.String) (salt : Guard.Salt) (oracle : soroban_sdk.address.Address)
    (rate positions : Std.U32) (minimum : Std.I128) (details : storage.PoolInitMeta),
    soroban_sdk.address.Address.require_auth admin = ok () →
    storage.extend_instance e = ok () →
    storage.get_pool_init_meta e = ok details →
    soroban_sdk.env.Env.panic_with_error (core.convert.IntoFrom
      soroban_env_common.error.Error.Insts.CoreConvertFromPoolFactoryError) e
      errors.PoolFactoryError.InvalidPoolInitArgs = fail panic →
    (rate >= pool_factory.SCALAR_7 ∨ positions < Guard.two ∨ positions > Guard.sixty ∨
      minimum < Blend.zero) →
    pool_factory.PoolFactoryContract.Insts.Pool_factoryPool_factoryPoolFactory.deploy
      e admin n salt oracle rate positions minimum = fail panic"""
    proof = """by
  intro host e admin n salt oracle rate positions minimum details h0 h1 h2 h3 bad
  simp only [Guard.two, Guard.sixty, Blend.zero] at bad
  simp only [pool_factory.PoolFactoryContract.Insts.Pool_factoryPool_factoryPoolFactory.deploy,
    h0, h1, h2, h3, bind_ok, bind_fail]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split
  · rfl
  · tauto"""
    return prelude, statement, proof


def _constructor(modules):
    funs = modules["Funs.lean"]
    body = funs.split("def contract.BackstopContract.__constructor\n")[1]
    iterator = body.split("  let iter ←\n    ")[1].split("\n  let drop_total ←")[0]
    prelude = _interface(modules) + """
def Guard.fifty : Std.I128 := 50000000#i128
abbrev Guard.Drop := soroban_sdk.vec.Vec (soroban_sdk.address.Address × Std.I128)
abbrev Guard.Iter := soroban_sdk.iter.UnwrappedIter (soroban_sdk.vec.VecTryIter
  (soroban_sdk.address.Address × Std.I128)) (soroban_sdk.address.Address × Std.I128)
  soroban_env_common.error.Error
noncomputable def Guard.iter [SDK] (drop_list : Guard.Drop) :=\n    """ + iterator + "\n"
    statement = """∀ [host : SDK] (e : soroban_sdk.env.Env)
    (token emitter blnd usdc factory : soroban_sdk.address.Address) (ds : Guard.Drop)
    (it : Guard.Iter) (amount backfill total cap : Std.I128),
    storage.set_backstop_token e token = ok () →
    storage.set_blnd_token e blnd = ok () →
    storage.set_usdc_token e usdc = ok () →
    storage.set_pool_factory e factory = ok () →
    Guard.iter ds = ok it →
    contract.BackstopContract.__constructor_loop it Blend.zero = ok amount →
    constants.MAX_BACKFILLED_EMISSIONS = ok backfill →
    amount + backfill = ok total →
    Guard.fifty * constants.SCALAR_7 = ok cap →
    ¬ total > cap →
    storage.set_drop_list e ds = ok () →
    contract.BackstopContract.__constructor e token emitter blnd usdc factory ds =
      storage.set_emitter e emitter"""
    proof = """by
  intro host e token emitter blnd usdc factory ds it amount backfill total cap
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  unfold Guard.iter at h4
  unfold Blend.zero at h5
  unfold Guard.fifty at h8
  simp only [contract.BackstopContract.__constructor, h0, h1, h2, h3, h4, h5, h6, h7, h8,
    if_neg h9, h10, bind_ok]"""
    return prelude, statement, proof


# Pin source positions, closure receipts, ABI and all emitted Lean modules. The
# latter are trusted templates only at the two checked revisions.
_TARGETS = {
    "backstop::__constructor": (
        "ea23dfbd01df0a82ab6453912fa23dc0da1d1e87a274d5822d044c0cc92920f6",
        "76cfc8385100d0a9985d8eb45db1aec1e99731dfee63b960b0a5778ee505d26d",
        _constructor, "constructor",
        "After the initial writes, iteration and checked arithmetic succeed, a drop total plus "
        "backfill at or below the cap proceeds from a successful drop-list write to the emitter setter."),
    "pool-factory::deploy": (
        "8a0cd1c004146deb4633de243274b7bcc441ed71e4bb89524543f7a9697e4719",
        "dce32bbbcf054742c107dafdb54025da4141a1047975daa841a6e592bd59732e",
        _deploy, "deploy",
        "After authorization, instance extension and metadata retrieval succeed, a rate at least "
        "SCALAR_7, a position limit outside 2 through 60, or a negative minimum yields a panic "
        "when the SDK rejects InvalidPoolInitArgs as specified."),
}


def candidates(scan, target, record, endpoint):
    if target not in _TARGETS:
        return []
    expected, modules_hash, builder, name, coverage = _TARGETS[target]
    require(record["entrypoints"] == [target] and
            fingerprint([endpoint[k] for k in ("source", "closure", "abi_sha256")]) == expected,
            "unrecognized unit recovery source")
    package, method = target.split("::")
    project = scan["packages"][package]
    folder = Path(project["wasm"]["path"]).parent
    if builder is _constructor:
        attempts = [a for a in project["attempts"] if a.get("endpoint") == method and a["mode"] == "native"]
        path = folder / "endpoint-1/contract.llbc"
    else:
        folder = folder.parent.parent / "translation-repair" / package / "boundary"
        attempts = json.loads((folder / "report.json").read_bytes())["attempts"]
        path = folder / "batch-1/contract.llbc"
    require(len(attempts) == 1 and attempts[0]["status"] == "failed" and path.resolve(strict=True) == path
            and "Unexpected result: Cps.Unit" in attempts[0]["stages"][-1]["diagnostics"],
            "expected one pinned Cps.Unit extraction")
    modules, bindings = generate(path, attempts[0]["artifacts"]["contract.llbc"])
    require(bindings["modules_sha256"] == modules_hash, "changed unit recovery modules")
    prelude, statement, proof = builder(modules)
    bindings["prelude_sha256"] = sha256(prelude.encode()).hexdigest()
    assumptions = [
        "Conditional Aeneas translation. Each retained SDK panic_with_error call returns Rust Never. "
        "A synthetic Panic is placed only on its unreachable normal successor.",
        "The SDK operations use an abstract interface with the explicit result premises in the theorem. "
        "The extraction uses the recorded ethnum compatibility adjustment.",
        "These result equations leave SDK implementation, host effects, Rust extraction and Wasm "
        "correspondence open.",
    ]
    if builder is _deploy:
        assumptions.append("Local storage helpers in this extraction are opaque. The theorem covers "
                           "the initialization guard after the stated helper calls succeed.")
    return [dict(name="UnitRecovery." + name, statement=statement, proof=proof, coverage=coverage,
                 prelude=prelude, bindings=bindings, scope="conditional", assumptions=assumptions)]
