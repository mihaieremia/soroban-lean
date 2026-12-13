"""Conservative, line-oriented design requirements for the offline source driver.

Examples (one independent requirement per line):
  `quota-policy::allowed` must return the smaller input.
  step must return the minimum of state and limit.
  quota-policy::total: On representable inputs, return the sum.
  cap-state::init initializes and cap-state::step preserves state at most 100.

Only blank lines and Markdown headings are structural. Each unsupported line
becomes a blocking property, including lines with no resolvable endpoint.
"""
from hashlib import sha256
import json
from pathlib import Path
import re

from .execution import CheckError, digest, require
from .goals import unique_object
from .project import create_files
from .spec_input import FORMAT, _description, compile_spec

IDENT = r"[A-Za-z_][A-Za-z_0-9]*"
TARGET = rf"(?:[a-zA-Z0-9_][a-zA-Z0-9_-]*::)?{IDENT}"
ENDPOINT = rf"(?:`{TARGET}`|{TARGET})"
RULE = re.compile(rf"({ENDPOINT})(?:\s*:\s*|\s+)(?:must\s+)?(.+)", re.ASCII)
NAMED = re.compile(rf"(?i:returns? the (minimum|maximum) of) ({IDENT}) and ({IDENT})\.?")
BOUND = re.compile(rf"({ENDPOINT}) initializes and ({ENDPOINT}) preserves ({IDENT}) "
                   r"at (most|least) (-?[0-9]{1,39})\.?")
BULLET = re.compile(r"^(?:[-*+]|[0-9]+[.)])\s+")


def _inventory(data):
    require(isinstance(data, dict) and data.get("status") == "completed" and
            isinstance(data.get("packages"), dict), "expected a completed scan")
    result = {}
    for package, project in data["packages"].items():
        require(project["status"] == "discovered", f"incomplete scan for {package}")
        for method in project["endpoints"]:
            name = f"{package}::{method['name']}"
            require(name not in result and method["abi"]["name"] == method["name"],
                    f"inconsistent ABI for {name}")
            result[name] = method["abi"]
    require(result, "empty ABI inventory")
    return result


def _resolve(token, inventory):
    name = token.strip("`")
    if inventory is None:
        require("::" in name, "qualify the method with its package or supply a scan")
        return name
    choices = [key for key in inventory if key == name or key.endswith("::" + name)]
    require(len(choices) == 1, f"unknown or ambiguous method {name}")
    return choices[0]


def _proposal(text, inventory):
    line = BULLET.sub("", text.strip())
    bound = BOUND.fullmatch(line)
    if bound:
        init, step, state, direction, number = bound.groups()
        start, update = (_resolve(token, inventory) for token in (init, step))
        package, first = start.split("::")
        other, transition = update.split("::")
        require(package == other and first != transition, "use distinct methods in one package")
        return dict(kind="invariant", entrypoints=[start, update], initializers=[first],
                    transitions={transition: state}, predicate={"max" if direction == "most" else "min": int(number)})
    match = RULE.fullmatch(line)
    require(match, "expected a method and a complete requirement on one line")
    target = _resolve(match[1], inventory)
    named = NAMED.fullmatch(match[2])
    if named:
        require(inventory is not None, "supply a scan to resolve argument names")
        args = sorted(i["name"] for i in inventory[target]["inputs"])
        require(named[2] != named[3] and sorted(named.group(2, 3)) == args,
                f"argument names do not match {target}")
        rule = dict(operation=named[1].lower()[:3])
    else:
        rule = _description(match[2])
    require("operation" in rule, "unrecognized requirement or additional conditions")
    if inventory is not None:
        abi = inventory[target]
        require([i["type"] for i in abi["inputs"]] == ["u32", "u32"] and abi["outputs"] == ["u32"],
                f"{target} must take two u32 inputs and return u32")
    return dict(kind="rule", entrypoints=[target], **rule)


def infer(document: Path, out: Path, scan: Path | None = None) -> dict:
    """Emit a cited srbl-spec-v1 and design.json. A draft grants no proof credit."""
    raw = document.read_bytes()
    doc_hash = sha256(raw).hexdigest()
    data = inventory = scan_hash = None
    if scan is not None:
        snapshot = scan.read_bytes()
        scan_hash = sha256(snapshot).hexdigest()
        data = json.loads(snapshot, object_pairs_hook=unique_object)
        inventory = _inventory(data)
    properties, citations, diagnostics = [], [], []
    targets = set()
    for number, line in enumerate(raw.decode("utf-8-sig").splitlines(), 1):
        if not line.strip() or re.match(r"^#{1,6}\s+", line.strip()):
            continue
        pid = f"design-L{number}"
        citation = f"{document.name}#L{number} sha256={doc_hash}"
        base = dict(id=pid, locked=True, description=f"[{citation}] {line.strip()}")
        record = dict(id=pid, line=number, quote=line, status="draft")
        try:
            prop = dict(**base, **_proposal(line, inventory))
            if data is not None:
                compile_spec(dict(format=FORMAT, entrypoints=prop["entrypoints"], properties=[prop]), data)
            targets.update(prop["entrypoints"])
            record["entrypoints"] = prop["entrypoints"]
        except CheckError as error:
            # A citation-prefixed description cannot be mistaken for an operation.
            # Unresolved requirements block the entire selected scope.
            record.update(status="open", diagnostic=str(error))
            diagnostics.append(f"Line {number}: {error}")
            prop = dict(**base, kind="rule")
        properties.append(prop)
        citations.append(record)
    require(properties, "no design requirements found")
    spec = dict(format=FORMAT, entrypoints=sorted(targets) or ["*"], infer=False, properties=properties)
    if data is not None:
        compile_spec(spec, data)
    spec_text = json.dumps(spec, indent=2) + "\n"
    report = dict(format="srbl-design-v1", status="incomplete" if diagnostics else "ready",
                  exit_code=3 if diagnostics else 0, diagnostics=diagnostics,
                  document=str(document.resolve()), document_sha256=doc_hash, scan_sha256=scan_hash,
                  spec=str(out.resolve() / "spec.json"), spec_sha256=sha256(spec_text.encode()).hexdigest(),
                  citations=citations, drafted=len(citations) - len(diagnostics), open=len(diagnostics))
    require(digest(document) == doc_hash and (scan is None or digest(scan) == scan_hash),
            "design document or scan changed during inference")
    create_files({out / "spec.json": spec_text, out / "design.json": json.dumps(report, indent=2) + "\n"})
    return report
