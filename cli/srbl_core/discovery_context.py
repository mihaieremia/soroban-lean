"""Build bounded discovery packets using resolved Rust methods and reachable helpers."""
import re
from hashlib import sha256
from pathlib import Path

from .evidence import fingerprint
from .execution import CheckError, require
from .infer import _Unsupported, _tokens
from .manifest import project_path

MAX_HELPERS = 12
MAX_BYTES = 32000


def render(tokens):
    """Join lexer tokens with spaces, but keep a macro bang on its name.

    `assert ! ( x > 0 )` reads to a model as "assert not"; `assert! ( x > 0 )` does not.
    """
    out = []
    for i, token in enumerate(tokens):
        if (token == "!" and out and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", out[-1])
                and i + 1 < len(tokens) and tokens[i + 1] in ("(", "[", "{")):
            out[-1] += "!"
        else:
            out.append(token)
    return " ".join(out)


def _snippet(root, row, name=None):
    """Pin a single method to its current file and remove literal and comment contents."""
    try:
        path = project_path(root, row["file"])
        require(path.suffix == ".rs" and path.relative_to(root).as_posix() == row["file"],
                "unexpected source path")
        raw = path.read_bytes()
        pin = sha256(raw).hexdigest()
        require(row["source_sha256"] == pin, "changed discovery file")
        method = row["method"] if name is not None else row["source"]
        digest = sha256(method.encode()).hexdigest()
        require(digest == row["method_sha256" if name is not None else "sha256"], "changed method")
        first, last = row["line"], row["end_line"]
        # Rust source positions count LF only, even when literals contain other separators.
        lines = raw.decode().split("\n")
        require(1 <= first <= last <= len(lines) and method in "\n".join(lines[first-1:last]),
                "method outside cited lines")
        tokens = list(_tokens(method))
        pos = tokens.index("fn")
        require(tokens.count("fn") == 1 and (name is None or tokens[pos+1] == name)
                and tokens[-1] == "}", "expected one Rust function")
        # A span containing a prior/next declaration must never be treated as a helper.
        require(tokens[:pos] in ([], ["pub"], ["pub", "(", "crate", ")"],
                                 ["pub", "(", "super", ")"], ["pub", "(", "self", ")"]),
                "unsupported method qualifier")
        depth = 0
        for index, token in enumerate(tokens):
            if token == "{":
                depth += 1
            if token == "}":
                depth -= 1
                require(depth > 0 or index == len(tokens)-1, "unexpected trailing method data")
            require(token != ";" or depth > 0, "missing method body")
        require(depth == 0, "invalid Rust method scope")
        return render(tokens), dict(file=row["file"], line=first, end_line=last,
                                      source_sha256=pin, method_sha256=digest)
    except (OSError, KeyError, TypeError, ValueError, IndexError, AttributeError, _Unsupported) as error:
        raise CheckError("unavailable or malformed discovery source") from error


def context(scan, target, resolved, closures, record):
    """No root-file fallback when the resolver rejected or could not locate a target."""
    row = resolved.get(target, {})
    require(row.get("status") == "resolved", "no unique resolved endpoint source")
    closure = (closures or {}).get(target, {})
    deps = record["dependencies"]
    if "source_locations" in deps or "helper_closures" in deps:
        from . import source_resolution, helper_closure
        require(deps.get("source_locations", {}).get(target) == source_resolution.receipt(row),
                "changed source location during discovery")
        receipt = helper_closure.receipt(closure) if "helpers" in closure else {}
        pin = receipt.pop("sha256", None)
        require(pin == deps.get("helper_closures", {}).get(target) == fingerprint(receipt),
                "changed helper inventory during discovery")
    root = Path(scan["workspace"]).resolve()
    rust, citation = _snippet(root, row, target.split("::")[1])
    require(deps.get("rust_sources", {}).get(target) == citation["source_sha256"],
            "missing or changed discovery source")
    budget = MAX_BYTES - len(rust.encode())
    require(budget >= 0, "resolved method exceeds discovery limit")
    incomplete = closure.get("status") != "complete"
    helpers, pins = [], [citation]
    for helper in closure.get("helpers", []):
        if len(helpers) >= MAX_HELPERS:
            incomplete = True
            break
        tokens, pin = _snippet(root, helper)
        budget -= len(tokens.encode())
        if budget < 0:
            incomplete = True
            break
        pins.append(pin)
        helpers.append(dict(rust=tokens, citation=f"rust#h{len(pins)-1} sha256={pin['source_sha256']}"))
    binding = dict(sources=pins, closure_sha256=closure.get("sha256"), incomplete=incomplete)
    return dict(rust=rust, citation=f"rust#{target} sha256={citation['source_sha256']}",
                helpers=helpers, incomplete=incomplete, context_sha256=fingerprint(binding)), binding
