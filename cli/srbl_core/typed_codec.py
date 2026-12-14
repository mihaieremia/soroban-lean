"""Checked *conditional* bindings for SDK-generated Soroban conversions.

Recover typed conversion signatures from both Charon passes. Check each
generated Lean dictionary and external signature against the Rust type and
span before exposing a parametric round-trip law to a proof generator.
No Rust conversion body is replaced by a proof of implementation equivalence.
"""
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import re

from . import diverging_calls
from .boundary_translation import _baseline
from .evidence import fingerprint
from .execution import CheckError, digest, require
from .extraction import link_sources
from .scan import CODEC_SELECTOR, _codec_evidence

PRELUDE = """
namespace SrblCodec

structure Codec (α : Type) (Val : Type) where
  encode : α → Val
  decode : Val → Option α
  roundtrip : ∀ x, decode (encode x) = some x

namespace Codec
variable {α Val : Type} (codec : Codec α Val)

theorem faithful (x y : α) : codec.encode x = codec.encode y ↔ x = y := by
  constructor
  · intro h
    have result := congrArg codec.decode h
    rw [codec.roundtrip, codec.roundtrip] at result
    exact Option.some.inj result
  · intro h
    exact congrArg codec.encode h

theorem reject (v : Val) (h : codec.decode v = none) (x : α) : v ≠ codec.encode x := by
  intro eq
  rw [eq, codec.roundtrip] at h
  cases h

theorem read_after_write (x : Option α) : (x.map codec.encode).bind codec.decode = x := by
  cases x with
  | none => rfl
  | some value => exact codec.roundtrip value

end Codec
end SrblCodec
"""

_VAL = "soroban_env_common::val::Val"
_TRAIT = "soroban_env_common::convert::TryFromVal"
_ERROR = "soroban_env_common::val::ConversionError"
_ENV = "soroban_sdk::env::Env"


def _adt_names(data):
    """Deduplication keys are local to the Charon type pool (not span ids)."""
    paths = {d["def_id"]: _name(d) for d in data["type_decls"] if d}
    result = {}
    pending = [data]
    while pending:
        item = pending.pop()
        if isinstance(item, list):
            pending.extend(item)
        elif isinstance(item, dict):
            pending.extend(item.values())
            pair = item.get("Value")
            if (isinstance(pair, list) and len(pair) == 2 and isinstance(pair[1], dict)
                    and isinstance(pair[1].get("Adt"), dict) and "id" in pair[1]["Adt"]):
                key, value = pair
                path = paths.get(value["Adt"]["id"])
                require(result.setdefault(key, path) == path, "ambiguous deduplicated type")
    return result


def _name(item):
    return "::".join(i["Ident"][0] for i in item["item_meta"]["name"] if "Ident" in i)


def _typename(types, ty):
    return types[ty["Deduplicated"] if "Deduplicated" in ty else ty["Value"][0]]


def _conversions(data, *, opaque):
    types = _adt_names(data)
    files = {f["id"]: f["name"].get("Local") for f in data["files"] if f}
    traits = {d["def_id"]: _name(d) for d in data["trait_decls"] if d}
    impls = {i["def_id"]: i for i in data["trait_impls"] if i}
    rows = []
    for fun in filter(None, data["fun_decls"]):
        meta = fun["item_meta"]
        if not (meta["is_local"] and meta["name"][-1].get("Ident") == ["try_from_val", 0]):
            continue
        if opaque and fun["body"] != "Opaque":
            continue
        if not opaque and not (isinstance(fun["body"], dict) and "Structured" in fun["body"]):
            continue
        require(not meta.get("has_errors"), "conversion has extraction errors")
        name = meta["name"]
        impl = impls[name[-2]["Impl"]["Trait"]]
        trait = impl["impl_trait"]
        require(traits[trait["id"]] == _TRAIT and
                [m["skip_binder"]["id"] for m in impl["methods"]] == [fun["def_id"]],
                "conversion is not the selected TryFromVal method")
        params = trait["generics"]["types"]
        output, env, arg, error = [_typename(types, p) for p in params[:4]]
        require(len(params) == 5 and env == _ENV and error == _ERROR and
                (output == _VAL) != (arg == _VAL), "unsupported conversion signature")
        rust_type = arg if output == _VAL else output
        require(rust_type.startswith(name[0]["Ident"][0] + "::"), "unexpected nonlocal conversion type")
        site = meta["span"]["Untagged"]["data"]
        rows.append(dict(direction="encode" if output == _VAL else "decode",
                         rust_type=rust_type, file=files[site["file_id"]],
                         span={k: site[k] for k in ("beg", "end")}, rust=_name(fun)))
    require(len({fingerprint(r) for r in rows}) == len(rows), "duplicate typed conversion")
    return rows


def _lean(row, funs, externals):
    """Match direction, local type, method signature, span and trait dictionary."""
    lean_type = row["rust_type"].split("::", 1)[1].replace("::", ".")
    arg, output = row["rust_type"], _VAL
    if row["direction"] == "decode":
        arg, output = output, arg
    arg_type = lean_type if arg != _VAL else _VAL.replace("::", ".")
    out_type = lean_type if output != _VAL else _VAL.replace("::", ".")
    prefix = row["rust"].removesuffix("try_from_val")
    pattern = f"{prefix}{{impl {_TRAIT}<{_ENV}, {arg}, {_ERROR}, !> for {output}}}"
    start, end = row["span"]["beg"], row["span"]["end"]
    site = f"Source: '{row['file']}', lines {start['line']}:{start['col']}-{end['line']}:{end['col']}"
    expected = f"/-- [{pattern}::try_from_val]: {site} Visibility: public -/ axiom "
    signature = (f" : soroban_sdk.env.Env → {arg_type} → Result (core.result.Result {out_type} "
                 "soroban_env_common.val.ConversionError)")
    matches = re.findall(re.escape(expected) + r"([\w.]+)\.try_from_val" + re.escape(signature),
                         " ".join(externals.split()))
    require(len(matches) == 1, "no unique typed external conversion")
    dictionary, = matches
    header = (f"/-- Trait implementation: [{pattern}] {site} -/ @[reducible] def {dictionary}"
              f" : soroban_env_common.convert.TryFromVal {out_type} soroban_sdk.env.Env {arg_type} "
              "soroban_env_common.val.ConversionError Never := {")
    function = dictionary + ".try_from_val"
    body = re.findall(re.escape(header) + r"([^{}]*)\}", " ".join(funs.split()))
    require(len(body) == 1 and body[0].strip().endswith("try_from_val := " + function),
            "different conversion dictionary or implementation")
    return dict(row, lean_type=lean_type, dictionary=dictionary, function=function)


@lru_cache(maxsize=6)
def _full(path, pin):
    """Keep only the small dispatcher inventory and conversion identities."""
    raw = path.read_bytes()
    require(sha256(raw).hexdigest() == pin, "native extraction changed")
    data = json.loads(raw)["translated"]
    rows = _conversions(data, opaque=False)
    files = {f["id"]: f["name"].get("Local") for f in data["files"] if f}
    original = []
    for fun in filter(None, data["fun_decls"]):
        meta = fun["item_meta"]
        if not meta["is_local"]:
            continue
        site = meta["span"].get("Untagged", {}).get("data", {})
        calls = set()
        todo = [fun["body"]] if _name(fun).endswith("invoke_raw") else []
        while todo:
            item = todo.pop()
            if isinstance(item, list):
                todo.extend(item)
            elif isinstance(item, dict):
                todo.extend(item.values())
                if "Call" in item:
                    calls.add(item["Call"]["call"]["func"].get("Regular", {}).get("kind", {}).get("Fun"))
        path_name = _name(fun)
        original.append(dict(id=fun["def_id"], path=path_name, name=path_name.split("::")[-1],
                             file=files.get(site.get("file_id")), local=True, calls=sorted(calls - {None}),
                             body_available=isinstance(fun["body"], dict) and "Structured" in fun["body"],
                             span={k: site.get(k) for k in ("beg", "end")}))
    return original, rows


def _bind(scan, target, endpoint):
    package, name = target.split("::")
    project = scan["packages"][package]
    rows = [e for e in project["endpoints"] if e["name"] == name]
    trials = [a for a in project["attempts"] if a["mode"] == "codec" and a.get("endpoint") == name
              and a["status"] == "generated" and a.get("opaque_codec") == CODEC_SELECTOR]
    require(len(rows) == len(trials) == 1, "expected one conditional conversion attempt")
    row, trial = rows[0], trials[0]
    evidence = row["codec_translation"]
    require(evidence == endpoint["codec_translation"] and evidence["status"] == "conditional" and
            fingerprint(row["abi"]) == endpoint["abi_sha256"], "changed codec evidence or ABI")
    folder = Path(trial["lean"]).parent.parent
    base = Path(project["wasm"]["path"]).resolve(strict=True).parent
    require(folder.resolve(strict=True) == folder and folder.parent == base and
            re.fullmatch(r"codec-[0-9]+", folder.name) and Path(trial["lean"]) == folder / "EndpointScan/Funs.lean",
            "different codec artifact location")
    pins = trial["artifacts"]

    def checked(file):
        path = folder / file
        raw = path.read_bytes()
        require(path.resolve() == path and sha256(raw).hexdigest() == pins[file], "changed codec input")
        return raw

    llbc = folder / "contract.llbc"
    data = json.loads(checked("contract.llbc"))["translated"]
    funs = checked("EndpointScan/Funs.lean").decode()
    externals = checked("EndpointScan/FunsExternal_Template.lean").decode()
    native, initial = _baseline(project)
    native_pin = initial["artifacts"]["contract.llbc"]
    require(native.resolve() == native and native.parent.parent == base and digest(native) == native_pin,
            "changed original conversion inventory")
    original, inventory = _full(native, native_pin)
    functions = link_sources(llbc, Path(trial["lean"]), full_span=True)
    identity = _codec_evidence(original, functions, name)
    require(all(identity[k] == evidence[k] for k in identity if k != "assumptions"),
            "cannot reconstruct original dispatcher and codec translation")
    workspace = Path(scan["workspace"]).resolve(strict=True)
    converted, sources = [], {}
    for conversion in _conversions(data, opaque=True):
        require(conversion in inventory, "codec missing from original type inventory")
        typed = _lean(conversion, funs, externals)
        path = workspace / typed["file"]
        require(path.is_relative_to(workspace) and path.resolve(strict=True) == path,
                "unexpected conversion source")
        raw = path.read_bytes()
        sources[typed["file"]] = sha256(raw).hexdigest()
        start, end = typed["span"]["beg"], typed["span"]["end"]
        require(start["line"] == end["line"] and start["line"] > 0 and
                0 <= start["col"] < end["col"], "invalid conversion span")
        site = raw.decode().split("\n")[start["line"]-1][start["col"]:end["col"]]
        require(site == "#[contracttype]" or re.fullmatch(r'contractimport!\(file = "[^"]+"\)', site),
                "unrecognized SDK-generated codec site")
        typed["source_sha256"] = sources[typed["file"]]
        typed["site"] = site
        converted.append(typed)
    require(len(converted) == len(identity["conversions"]) and converted,
            "incomplete typed conversion inventory")
    require(digest(llbc) == pins["contract.llbc"] and digest(Path(trial["lean"])) == pins["EndpointScan/Funs.lean"],
            "changed translation during binding")
    bindings = dict(funs_sha256=pins["EndpointScan/Funs.lean"], llbc_sha256=pins["contract.llbc"],
                    codec_native_sha256=native_pin, codec_source_sha256=fingerprint(sources),
                    codec_sha256=fingerprint(converted), codec_prelude_sha256=sha256(PRELUDE.encode()).hexdigest(),
                    codec_external_sha256=pins["EndpointScan/FunsExternal_Template.lean"])
    diverging_calls.bind(bindings, llbc)
    return dict(prelude=PRELUDE, conversions=converted, bindings=bindings, assumptions=diverging_calls.evidence(llbc).get("assumptions", []) + [
        "Assumes typed SDK conversion round trips on representable values. The generated TryFromVal "
        "dictionaries and signatures are bound, but their opaque bodies have no implementation proof.",
        "The codec law concerns one type at a time. It does not imply cross-type separation, host "
        "correspondence, or rejection of every malformed value."])


def bind(scan, target, endpoint):
    try:
        return _bind(scan, target, endpoint)
    except (OSError, KeyError, TypeError, ValueError, IndexError, AttributeError) as error:
        raise CheckError("incomplete SDK conversion evidence") from error
