"""Conservative, line-oriented design requirements for the offline source driver.

Examples (one independent requirement per line):
  `quota-policy::allowed` must return the smaller input.
  step must return the minimum of state and limit.
  quota-policy::total: On representable inputs, return the sum.
  total must return the sum of left and right when the result fits in u32.
  spend returns balance minus cost when cost <= balance.
  quote returns (net, charge) totaling amount with charge = floor(amount * rate / 10000) for rate <= 10000.
  cap-state::init initializes and cap-state::step preserves state at most 100.

Only blank lines and Markdown headings are structural. The existing rounded
fee policy also works as one complete paragraph. Each unsupported line
becomes a blocking property, including lines with no resolvable endpoint.
"""
from hashlib import sha256
import json
from pathlib import Path
import re

from .execution import CheckError, digest, require
from .fee_rule import parameters
from .goals import unique_object
from .project import create_files
from .quantified import quantified_rule
from .spec_input import FORMAT, _description, compile_spec

IDENT = r"[A-Za-z_][A-Za-z_0-9]*"
TARGET = rf"(?:[a-zA-Z0-9_][a-zA-Z0-9_-]*::)?{IDENT}"
ENDPOINT = rf"(?:`{TARGET}`|{TARGET})"
RULE = re.compile(rf"({ENDPOINT})(?:\s*:\s*|\s+)(?:must\s+)?(.+)", re.ASCII)
NAMED = re.compile(rf"(?i:returns? the (minimum|maximum) of) ({IDENT}) and ({IDENT})\.?")
RETURN = re.compile(r"(?i:returns?) (.+?)\.?")
AGGREGATE = re.compile(rf"(?i:the (sum|product) of) ({IDENT}) and ({IDENT})")
INFIX = re.compile(rf"({IDENT}) (plus|times|minus|\+|\*|-) ({IDENT})")
ORDERED = re.compile(rf"({IDENT}) (?:minus|-) ({IDENT}) when "
                     r"(?:\2 (?:<=|≤|is at most) \1|\1 (?:>=|≥|is at least) \2)")
OPERATIONS = {"sum": "add", "plus": "add", "+": "add", "product": "mul",
              "times": "mul", "*": "mul", "minus": "sub", "-": "sub"}
# Both forms explicitly state the output order, conservation, rounding and the
# inclusive domain. The denominator alone never implies a restricted rate.
FEE_RETURN = r"\(net, charge\) totaling amount"
FEE = (
    re.compile(FEE_RETURN + r"\. Charge equals the (floor|ceiling) of amount times rate "
               r"divided by ([1-9][0-9]{0,9}) for rates from zero through \2"),
    re.compile(FEE_RETURN + r" with charge = (floor|ceiling)\(amount \* rate / ([1-9][0-9]{0,9})\) "
               r"for rate (?:<=|≤|at most) \2"),
)
FEE_POLICY = re.compile(
    rf"For every u32 amount and every u32 rate at most ([1-9][0-9]{{0,9}}), ({ENDPOINT}) succeeds "
    r"and returns \(net, charge\)\. The charge is amount times rate divided by "
    r"\1 rounded (down|up)\. Net plus charge must equal amount\.")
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


def _named_operation(text):
    """Return (operation, first argument, second argument) only on an explicit domain."""
    named = NAMED.fullmatch(text)
    if named:
        return named[1].lower()[:3], named[2], named[3]
    prefix = "on representable inputs, "
    scoped = text.lower().startswith(prefix)
    match = RETURN.fullmatch(text[len(prefix):] if scoped else text)
    if not match:
        return None
    body = match[1]
    if not scoped:
        guarded = ORDERED.fullmatch(body)
        if guarded:
            return "sub", guarded[1], guarded[2]
        suffix = " when the result fits in u32"
        if not body.endswith(suffix):
            return None
        body = body[:-len(suffix)]
    aggregate = AGGREGATE.fullmatch(body)
    if aggregate:
        return OPERATIONS[aggregate[1].lower()], aggregate[2], aggregate[3]
    infix = INFIX.fullmatch(body)
    if infix:
        return OPERATIONS[infix[2]], infix[1], infix[3]
    return None


def _fee_rule(rounding, denominator, abi, target):
    op = f"fee-{rounding}"
    require(parameters(f"{op}-{denominator}"), "fee denominator must be between 2 and 4294967295")
    require(abi is not None, "supply a scan to resolve the fee split ABI")
    require([(i["name"], i["type"]) for i in abi["inputs"]] == [("amount", "u32"), ("rate", "u32")]
            and abi["outputs"] == [{"tuple": {"value_types": ["u32", "u32"]}}],
            f"{target} must take amount and rate in order and return a u32 pair")
    return dict(operation=op, denominator=int(denominator))


def _rule(text, abi, target):
    fee = re.fullmatch(
        r"For every u32 amount and every rate from 0 through ([1-9][0-9]{0,9}) basis points, "
        r"succeed and return " + FEE_RETURN +
        r"\. Charge equals the mathematical (floor|ceiling) of amount times rate divided by \1\.?", text)
    if fee:
        return _fee_rule(fee[2], fee[1], abi, target)
    quantified = quantified_rule(text, abi)
    if quantified:
        return quantified
    result = RETURN.fullmatch(text)
    if result:
        for pattern in FEE:
            fee = pattern.fullmatch(result[1])
            if fee:
                return _fee_rule(fee[1], fee[2], abi, target)
    named = _named_operation(text)
    if named:
        op, first, second = named
        require(abi is not None, "supply a scan to resolve argument names")
        args = [i["name"] for i in abi["inputs"]]
        require(first != second and sorted((first, second)) == sorted(args),
                f"argument names do not match {target}")
        require(op != "sub" or args == [first, second], "subtract the second ABI argument from the first")
        rule = dict(operation=op)
    else:
        rule = _description(text)
    require("operation" in rule, "unrecognized requirement or additional conditions")
    if abi is not None:
        require([i["type"] for i in abi["inputs"]] == ["u32", "u32"] and abi["outputs"] == ["u32"],
                f"{target} must take two u32 inputs and return u32")
    return rule


def _proposal(text, inventory):
    line = BULLET.sub("", text.strip())
    policy = FEE_POLICY.fullmatch(" ".join(line.split()))
    if policy:
        target = _resolve(policy[2], inventory)
        rounding = "floor" if policy[3] == "down" else "ceiling"
        rule = _fee_rule(rounding, policy[1], inventory[target] if inventory is not None else None, target)
        return dict(kind="rule", entrypoints=[target], **rule)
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
    rule = _rule(match[2], inventory[target] if inventory is not None else None, target)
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
    text = raw.decode("utf-8-sig")
    # Join only the exact wrapped policy. Other multi-line claims remain
    # separate obligations so that extra conditions cannot disappear.
    lines = [text.rstrip("\r\n")] if FEE_POLICY.fullmatch(" ".join(text.split())) else text.splitlines()
    for number, line in enumerate(lines, 1):
        if not line.strip() or re.match(r"^#{1,6}\s+", line.strip()):
            continue
        pid = f"design-L{number}"
        citation = f"{document.name}#L{number} sha256={doc_hash}"
        base = dict(id=pid, locked=True, description=f"[{citation}] {line.strip()}")
        record = dict(id=pid, line=number, quote=line, status="draft")
        if len(line.splitlines()) > 1:
            record["end_line"] = number + len(line.splitlines()) - 1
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
