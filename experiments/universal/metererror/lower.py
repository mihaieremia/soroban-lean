"""Localize production error constructors and select their dependency-closed Lean definitions."""
from copy import deepcopy
import re

HOST = "soroban-env-host-30.0.1/src/"
COMMON = "soroban-env-common-30.0.1/src/"
METHODS = {
    11: (HOST+"budget.rs", 1404, "charge"),
    12: (HOST+"budget.rs", 1388, "bulk_charge"),
    13: (HOST+"budget.rs", 1528, "get_wasmi_fuel_remaining"),
    23: (HOST+"host/error.rs", 223, "try_borrow_mut_or_err"),
    27: (HOST+"budget.rs", 246, "charge"),
    37: (HOST+"host/error.rs", 174, "from"),
    54: (HOST+"host/error.rs", 224, "try_borrow_mut_or_err::call_once"),
    65: (COMMON+"error.rs", 137, "from"),
    78: (COMMON+"error.rs", 311, "from_type_and_code"),
    106: (COMMON+"error.rs", 23, "from_major_minor"),
    114: (COMMON+"val.rs", 760, "from_major_minor_and_tag"),
    121: (COMMON+"val.rs", 754, "from_body_and_tag"),
    125: (COMMON+"val.rs", 34, "MINOR_BITS"),
    130: (COMMON+"val.rs", 21, "TAG_BITS"),
}


def localize(data):
    data = deepcopy(data)
    tr = data["translated"]
    for idx, (path, line, method) in METHODS.items():
        f = tr["fun_decls"][idx]
        meta = f["item_meta"]
        span = meta["span"]["Untagged"]["data"]
        name = "::".join(p["Ident"][0] for p in meta["name"] if "Ident" in p)
        if (not name.endswith("::"+method) or span["beg"]["line"] != line or
                not tr["files"][span["file_id"]]["name"]["Local"].endswith("/"+path)
                or "Structured" not in f["body"] or meta["is_local"]):
            raise ValueError(f"changed {idx}: {name}")
        if idx >= 37:
            meta["is_local"] = True
    return data


def select(raw, shared, dirty):
    host = "soroban_env_host.host.error.HostError"
    pair = "soroban_env_common.error.Error.Insts.CoreConvertFromPairScErrorTypeScErrorCode"
    borrow = "soroban_env_host.host.error.TryBorrowOrErrRefCellT.try_borrow_mut_or_err.closure"
    names = {"soroban_env_common."+n for n in (
        "val.Tag", "val.Val", "val.TAG_BITS", "val.MINOR_BITS", "val.Val.from_body_and_tag",
        "val.Val.from_major_minor_and_tag", "error.Error", "error.Error.from_major_minor",
        "error.Error.from_type_and_code")}
    names.update((host, host+".Insts.CoreConvertFrom.from", pair, pair+".from", borrow,
                  borrow+".Insts.CoreOpsFunctionFnOnceTupleBorrowMutErrorError.call_once",
                  "core.cell.BorrowMutError"))
    text = re.sub(r"\b(ScErrorType|ScErrorCode)\b", r"Meter\1", raw)
    blocks = ["import MeterDomain\nopen Aeneas Aeneas.Std Result ControlFlow Error\n"
              "noncomputable section\nnamespace NativeMeter\nvariable {D : Type}"]
    for block in text.split("\n\n"):
        m = re.search(r"^(?:def|structure|inductive)\s+(\S+)", block, re.M)
        if m and m[1] in names:
            names.remove(m[1])
            blocks.append(block)
    if names:
        raise ValueError(names)
    for enum in ("sc_error_type.MeterScErrorType", "sc_error_code.MeterScErrorCode"):
        tag = "inductive stellar_xdr.generated."+enum+" where"
        start = text.index(tag)
        if text[start:text.index("\n\n",start)] not in shared:
            raise ValueError("different discriminant order")
    chosen = "\n\n".join(blocks).replace("stellar_xdr.generated", "srbl_host30.stellar_xdr.generated")
    chosen = re.sub(r"\bTag\b", "MeterErrorTag", chosen)
    chosen = chosen.replace(host+" where", host+" (D : Type) where").replace(
        "soroban_env_host.host.error.DebugInfo", "D").replace("Result "+host, "Result ("+host+" D)")
    return chosen+"\n\n"+dirty_call(dirty)+"\n\nend NativeMeter\n#assert_module_standard_axioms\n"


def dirty_localize(data):
    data = deepcopy(data)
    tr = data["translated"]
    for idx, path, line in ((20, "vm/fuel_refillable.rs", 22), (26, "host/error.rs", 307)):
        meta = tr["fun_decls"][idx]["item_meta"]
        span = meta["span"]["Untagged"]["data"]
        if (not tr["files"][span["file_id"]]["name"]["Local"].endswith("/"+HOST+path)
                or span["beg"]["line"] != line or meta["is_local"]):
            raise ValueError("dirty branch drift")
        meta["is_local"] = True
    return data


def dirty_call(raw):
    """Abstract the downstream diagnostic handler, preserving its arguments and return."""
    fn = "soroban_env_host.host.error.Host.err"
    body = raw[raw.index("def "+fn):].split("\n\n")[0]
    params = " {H R : Type} (handle : H → U64 → Str → Slice U64 → Result R)"
    body = body.replace("def "+fn, "def forward"+params)
    body = body.replace("(self : soroban_env_host.host.Host)", "(self : H)")
    body = body.replace("Result soroban_env_host.host.error.HostError", "Result R")
    body = body.replace("soroban_env_host.host.Host.Insts.Soroban_env_hostHostErrorErrorHandler.error", "handle")
    payload = raw[raw.index("      let s ←\n        lift (Array.to_slice (Std.Array.empty"):]
    payload = payload[:payload.index("      ok (core.result.Result.Err he, self)")]
    payload = payload.replace(fn+" host", "forward handle host")
    code = body+"\n\ndef invoke"+params+" (host : H) : Result R := do\n"+payload+"      ok he"
    code = re.sub(r"\b(ScErrorType|ScErrorCode)\b", r"Meter\1", code)
    return code.replace("stellar_xdr.generated", "srbl_host30.stellar_xdr.generated")
