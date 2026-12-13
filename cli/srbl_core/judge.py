"""Offline screening of a Lean proposition, independent of the candidate proof.

The portable screen inspects syntax. The Lean probe tries to prove the
statement with an arbitrary method or arbitrary result. Absence of a finding
does not establish non-vacuity, agreement with prose or contract correctness.
"""
from dataclasses import dataclass
from math import inf
from pathlib import Path
import re
import subprocess
from string import Template

from . import lean_env
from .execution import CheckError, run
from .lean import SIGNATURE_VALUE, statement_hashes
from .manifest import IDENT


@dataclass(frozen=True)
class Group:
    opener: str
    body: tuple


_PAIRS = {"(": ")", "[": "]", "{": "}", "⦃": "⦄", "⟨": "⟩"}
_COMMENT = re.compile(r"/-|-/")
_TOKEN = re.compile(r"""\s+|#\w+|--[^\n]*|"(?:\\.|[^"\\])*"|«[^»]*»|[\w']+(?:\.[\w']+)*|:=|=>|->|<=|>=|!=|.""")
_ALIASES = {"->": "→", "<=": "≤", ">=": "≥", "!=": "≠", "forall": "∀"}
_COMMANDS = {"def", "abbrev", "example", "theorem", "lemma", "open", "end", "namespace",
             "run_cmd", "set_option", "private", "inductive", "section", "#check", "#print", "#eval"}
_RELATIONS = {"=", "≠", "<", ">", "≤", "≥", "↔"}
_SCALAR = re.compile(r"(?:Aeneas\.)?Std\.([UI])(8|16|32|64|128)")


def _tokens(source):
    """Keep groups intact so guarded bounds never become unconditional premises."""
    stack, body = [], []
    pos = 0
    while pos < len(source):
        if source.startswith("/-", pos):
            level = 1
            for delim in _COMMENT.finditer(source, pos + 2):
                level += 1 if delim[0] == "/-" else -1
                if not level:
                    pos = delim.end()
                    break
            else:
                raise ValueError("unclosed comment")
            continue
        token = _TOKEN.match(source, pos)[0]
        pos += len(token)
        if token.isspace() or token.startswith("--"):
            continue
        if token == '"':
            raise ValueError("unclosed string")
        if token in _PAIRS:
            if len(stack) >= 96:
                raise ValueError("excessive nesting")
            stack.append((token, body))
            body = []
        elif token in _PAIRS.values():
            if not stack or _PAIRS[stack[-1][0]] != token:
                raise ValueError("unmatched delimiter")
            opener, outer = stack.pop()
            outer.append(Group(opener, tuple(body)))
            body = outer
        else:
            body.append(_ALIASES.get(token, token))
    if stack:
        raise ValueError("unclosed delimiter")
    return tuple(body)


def _claim(tokens, name):
    """Select the proposition, never proof bodies, imports or witness examples."""
    offsets = [i for i, t in enumerate(tokens) if t in _COMMANDS]
    if not offsets and name is None:
        return tokens
    claims = []
    for i, end in zip(offsets, offsets[1:] + [len(tokens)]):
        decl = tokens[i:end]
        if len(decl) < 3 or (name and decl[1] != name):
            continue
        if decl[0] in ("def", "abbrev") and decl[2:5] == (":", "Prop", ":="):
            claims.append(decl[5:])
        elif decl[0] in ("theorem", "lemma") and decl[2] == ":":
            claims.append(decl[3:decl.index(":=")] if ":=" in decl else decl[3:])
    if len(claims) != 1:
        raise ValueError("expected one standalone proposition, select its declaration by name")
    return claims[0]


def _strip(term):
    while len(term) == 1 and isinstance(term[0], Group) and term[0].opener == "(":
        term = term[0].body
    return term


def _walk(term):
    for token in term:
        yield token
        if isinstance(token, Group):
            yield from _walk(token.body)


def _parts(term, op):
    start = 0
    for i, token in enumerate(term):
        if token == op:
            yield _strip(term[start:i])
            start = i + 1
    yield _strip(term[start:])


def _relation(term):
    indices = [i for i, t in enumerate(term) if t in _RELATIONS]
    if len(indices) == 1:
        i = indices[0]
        return _strip(term[:i]), term[i], _strip(term[i + 1:])
    return None, None, None


def _range(typ):
    match = _SCALAR.fullmatch(typ)
    if match:
        width = int(match[2])
        end = 2 ** (width - (match[1] == "I"))
        return (0 if match[1] == "U" else -end, end - 1)


def _domain(term):
    """Peel universal binders and implications. Do not descend into conditionals."""
    premises, limits = [], {}
    term = _strip(term)
    while term:
        if term[0] == "∀" and "," in term:
            comma = term.index(",")
            args, term = term[1:comma], _strip(term[comma + 1:])
            groups = [args] if ":" in args else [g.body for g in args if isinstance(g, Group)]
            for group in groups:
                if ":" not in group:
                    continue
                colon = group.index(":")
                typ = _strip(group[colon + 1:])
                interval = _range(typ[0]) if len(typ) == 1 and isinstance(typ[0], str) else None
                if typ == ("Nat",) or interval:
                    for arg in group[:colon]:
                        if isinstance(arg, str):
                            limits[(arg + ".val" if interval else arg,)] = interval or (0, inf)
                else:
                    premises.append(typ)
        elif "→" in term:
            arrow = term.index("→")
            premises.append(_strip(term[:arrow]))
            term = _strip(term[arrow + 1:])
        else:
            break
    facts = {part for p in premises for part in (_parts(p, "∧") if "∨" not in p and "→" not in p else [p])}
    return facts, limits, term


def _literal(term):
    if len(term) == 3 and term[:2] == ("2", "^") and term[2] in ("8", "16", "32", "64", "128"):
        return 2**int(term[2])
    if len(term) == 1 and isinstance(term[0], str):
        if re.fullmatch(r"[0-9]{1,40}", term[0]):
            return int(term[0])
        typ, _, field = term[0].rpartition(".")
        interval = _range(typ)
        if interval and field in ("min", "max"):
            return interval[1 if field == "max" else 0]


def _contradiction(facts, limits):
    for fact in facts:
        if fact in (("False",), ("Empty",), ("Fin", "0")):
            return True
        if fact[:1] == ("¬",) and (_strip(fact[1:]) in facts or _strip(fact[1:]) == ("True",)):
            return True
        if any(t in fact for t in ("∨", "→", "if", "¬")):
            continue
        left, op, right = _relation(fact)
        if not op:
            continue
        if left == right and op in ("≠", "<", ">"):
            return True
        if op == "=" and (left + ("≠",) + right in facts or right + ("≠",) + left in facts):
            return True
        if op in (">", "≥"):
            left, right, op = right, left, "<" if op == ">" else "≤"
        if op == "<" and (right + ("≤",) + left in facts or left + ("≥",) + right in facts
                          or right + ("<",) + left in facts or left + (">",) + right in facts):
            return True
        if op not in ("<", "≤", "="):
            continue
        for key, value, lower in ((left, right, False), (right, left, True)):
            n = _literal(value)
            if n is None:
                continue
            k = _literal(key)
            lo, hi = limits.get(key, (-inf, inf)) if k is None else (k, k)
            if lower or op == "=":
                lo = max(n + (op == "<"), lo)
            if not lower or op == "=":
                hi = min(n - (op == "<"), hi)
            if lo > hi:
                return True
            limits[key] = (lo, hi)
    return False


def _trivial(term, facts):
    if term == ("True",) or term in facts:
        return True
    if "∨" in term:
        return any(_trivial(p, facts) for p in _parts(term, "∨"))
    if "∧" in term:
        return all(_trivial(p, facts) for p in _parts(term, "∧"))
    left, op, right = _relation(term)
    return op in ("=", "↔", "≤", "≥") and left == right


def _screen(term, issues, results=()):
    facts, limits, conclusion = _domain(term)
    if not conclusion:
        raise ValueError("empty conclusion")
    if _contradiction(facts, limits):
        issues.append("contradictory_premises: domain appears empty")
    if _trivial(conclusion, facts):
        issues.append("trivial_conclusion: conclusion is tautological or already assumed")
    for result in results:
        if isinstance(result, Group) and result.body[1:2] == (":",):
            result = result.body[0]
        if not isinstance(result, str):
            raise ValueError("unsupported result binder")
        used = any(isinstance(t, str) and t.split(".")[0] == result
                   for part in _parts(conclusion, "∧") if not _trivial(part, facts)
                   for t in _walk(part))
        if result == "_" or not used:
            issues.append(f"ignored_result: postcondition does not constrain {result}")


def judge(signature: str, root: str, *, name: str | None = None) -> list[str]:
    """Report syntactic concerns for one selected declaration or a bare proposition."""
    if not IDENT.fullmatch(root):
        return ["missing_target: expected a qualified generated method name"]
    issues = []
    try:
        term = _claim(_tokens(signature), name)
        if root not in _walk(term):
            issues.append(f"missing_target: proposition does not reference {root}")
        _screen(term, issues)
        for group in _walk(term):
            if isinstance(group, Group) and group.opener == "⦃":
                if "=>" not in group.body or group.body[0] == "=>":
                    raise ValueError("expected a result binder")
                arrow = group.body.index("=>")
                _screen(group.body[arrow + 1:], issues, group.body[:arrow])
    except ValueError as exc:
        issues.append(f"unsupported_signature: {exc}")
    return list(dict.fromkeys(issues))


# Substitute in the elaborated expression. Replacing source text could miss
# aliases or change how Lean infers types. A successful challenge is checked
# as a fresh theorem, and can only reduce the credit awarded to the claim.
_CHALLENGE = Template(r"""
open Lean Meta Elab Command Tactic in
set_option maxHeartbeats 1000000 in
run_cmd do
  let env ← getEnv
  let some (.defnInfo decl) := env.constants.map₂.find? `$name
    | throwError "expected a local proposition"
  unless decl.type == mkSort .zero && decl.value.getUsedConstants.contains `$root do
    throwError "expected the specified target in the proposition"
  let info := decl
$normalize  let payload := Json.mkObj [("name", toJson "$name"), ("type", toJson (reprStr statement))]
  logInfo m!"SRBL_THEOREM_TYPE {payload.compress}"
  let target ← getConstInfo `$root
  $audit
  unless target.levelParams.isEmpty do
    throwError "expected a monomorphic target"
  liftTermElabM do
    let general ← withLocalDeclD `arbitraryMethod target.type fun method => do
      let value := decl.value.replace fun e => if e.isConstOf target.name then some method else none
      mkForallFVars #[method] value
    let challenges ← forallTelescope general fun xs body => do
      -- A kernel proof of False under every binder identifies an empty domain
      -- even if the statement's conclusion is too complex for the tactics.
      let empty ← mkForallFVars xs (mkConst ``False)
      let goals := [("domain", empty), ("independent", general)]
      unless body.isAppOfArity `Aeneas.Std.WP.spec 3 do return goals
      let post := body.appArg!
      let ty := body.getAppArgs[0]!
      let free ← withLocalDeclD `arbitraryResult ty fun r => do
        mkForallFVars (xs.push r) (mkApp post r).headBeta
      let goals := goals ++ [("postcondition", free)]
      unless ty.isAppOfArity ``Prod 2 do return goals
      -- Check whether either component can change arbitrarily while the
      -- other remains fixed, even when both occur in the surface syntax.
      let left := ty.getAppArgs[0]!
      let right := ty.getAppArgs[1]!
      withLocalDeclD `a left fun a => withLocalDeclD `b right fun b => do
        let pair ← mkAppM ``Prod.mk #[a, b]
        let holds := mkApp post pair
        let swap (first : Bool) := withLocalDeclD `replacement (if first then left else right) fun r => do
          let args := if first then #[r, b] else #[a, r]
          let changed ← mkAppM ``Prod.mk args
          let implication ← mkArrow holds (mkApp post changed)
          mkForallFVars (xs ++ #[a, b, r]) implication
        return goals ++ [("first", ← swap true), ("second", ← swap false)]
    for (tag, goal) in challenges do
      let probe ← mkFreshExprMVar goal
      let rest ← Tactic.run probe.mvarId! do
        evalTactic (← `(tactic|
          try (intros; solve
            | assumption
            | rfl
            | contradiction
            | omega
            | simp_all <;> omega
            | simp only [Aeneas.Std.WP.uncurry'_eq] <;> omega)))
      if rest.isEmpty then
        let nm := Name.mkSimple ("SrblChallenge_" ++ tag)
        let proof ← instantiateMVars probe
        addDecl <| Declaration.thmDecl { «name» := nm, «type» := goal, levelParams := [], «value» := proof }
        for ax in ← collectAxioms nm do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "nonstandard axiom in challenge"
        logInfo ("SRBL_CHALLENGE " ++ tag)
    logInfo "SRBL_CHALLENGE done"
""")


_AUDIT_MODULE = """
  let some idx := env.getModuleIdxFor? target.name | throwError "expected imported target"
  unless env.header.moduleNames[idx.toNat]! == `__MODULE__ do
    throwError "unexpected target module"
  unless target.isDefinition do
    throwError "expected a generated definition"
  -- The only references expanded in statement are local numeric bounds.
  for ref in statement.getUsedConstants do
    if env.constants.map₂.contains ref then
      throwError "proposition depends on a local declaration"
  for ref in decl.value.getUsedConstants do
    if env.constants.map₂.contains ref then
      for ax in ← collectAxioms ref do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "unsupported axiom in numeric bound"
"""


def challenge(signature: str, name: str, lean: Path, out: Path, root: str, *,
              expected: str | None = None, module: str | None = None, context=None) -> list[str]:
    """Challenge a local Prop definition in a primed Lean project, after building imports."""
    names = (name, root, module) if module is not None else (name, root)
    if not all(IDENT.fullmatch(s) for s in names):
        return ["probe_failed: invalid name"]
    path, log = out.resolve() / "challenge.lean", out.resolve() / "challenge.log"
    audit = _AUDIT_MODULE.replace("__MODULE__", module) if module else ""
    source = _CHALLENGE.substitute(name=name, root=root, audit=audit, normalize=SIGNATURE_VALUE)
    try:
        path.write_text(signature + "\n" + source)
        lean_env.check(run, lean, ["--root", path.parent, path], log, 90, context)
        if expected is not None and statement_hashes(log, [name])[name] != expected:
            return ["probe_failed: challenge elaborated a different statement"]
        tags = re.findall(r"^(?:.*: info: )?SRBL_CHALLENGE (.+)$", log.read_text(), re.M)
    except (OSError, ValueError, CheckError, subprocess.TimeoutExpired):
        return ["probe_failed: Lean challenge failed or unavailable, inspect challenge.log"]
    order = ("domain", "independent", "postcondition", "first", "second", "done")
    if not tags or tags[-1] != "done" or tags != [t for t in order if t in tags]:
        return ["probe_failed: unexpected Lean challenge output"]
    issues = []
    if "domain" in tags:
        return ["empty_domain: Lean proved the premises impossible for an arbitrary method"]
    if "independent" in tags:
        issues.append("independent_claim: Lean proved the statement for an arbitrary method")
    if "postcondition" in tags:
        issues.append("trivial_postcondition: Lean proved the postcondition for every return value")
    else:
        for component in ("first", "second"):
            if component in tags:
                issues.append(f"ignored_result: Lean proved the {component} component can vary freely")
    return issues
