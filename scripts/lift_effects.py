"""Lift a checked subset of split Aeneas Lean definitions over abstract effects."""

import json
from pathlib import Path
import re


IDENT = r"[A-Za-z_][A-Za-z_0-9']*"
NAME = rf"{IDENT}(?:\.{IDENT})*"
NAME_TOKEN = re.compile(NAME)
PACKAGE = re.compile(r"[A-Z][A-Za-z_0-9]*")
TYPE = re.compile(r"[A-Za-z_0-9'.()×→\s]+")
EXPRESSION = re.compile(r"[A-Za-z_0-9'.(),+*/%\s-]+")
COMPLEX = {"by", "do", "else", "for", "fun", "have", "if", "in", "let", "match", "return", "then", "where", "with"}
RESULT = re.compile(r"(?:Aeneas\.Std\.|Std\.)?Result\s+(.+)", re.DOTALL)
OK = {"ok", "Result.ok", "Std.Result.ok", "Aeneas.Std.Result.ok"}
FAIL = {"fail", "Result.fail", "Std.Result.fail", "Aeneas.Std.Result.fail"}
RESERVED = {"m", "ok", "fail", "pure"}
LET = re.compile(rf"let\s+({IDENT})\s*:=\s*(.+)")
CALL = re.compile(rf"(?:(let\s+({IDENT})\s*←\s+))?({NAME})(.*)")


def split_top_level(text, delimiter):
    """Split an emitted signature on delimiters outside parenthesized types."""
    parts, start, depth = [], 0, 0
    for index, char in enumerate(text):
        if char == "(":
            depth += 1
        elif char == ")":
            depth -= 1
            if depth < 0:
                raise ValueError("unbalanced parentheses")
        elif depth == 0 and text.startswith(delimiter, index):
            parts.append(text[start:index].strip())
            start = index + len(delimiter)
    if depth:
        raise ValueError("unbalanced parentheses")
    return [*parts, text[start:].strip()]


def identifiers(text):
    return {name for token in NAME_TOKEN.findall(text) for name in (token, token.split(".")[0])}


def check_term(text, shape, description):
    if (not shape.fullmatch(text) or "--" in text or "/-" in text
            or identifiers(text) & COMPLEX):
        raise ValueError(f"unsupported {description}: {text!r}")
    split_top_level(text, ",")
    return text


def result_type(text):
    result = RESULT.fullmatch(text)
    if result is None:
        raise ValueError(f"expected an Aeneas Result type, found {text!r}")
    return check_term(result[1], TYPE, "Result payload type")


def parameters(text):
    names, start, depth = [], 0, 0
    for index, char in enumerate(text):
        if depth == 0 and char.isspace():
            continue
        if char == "(":
            if depth == 0:
                start = index
            depth += 1
        elif char == ")" and depth:
            depth -= 1
            if depth == 0:
                binder = re.fullmatch(rf"\s*({IDENT}(?:\s+{IDENT})*)\s*:\s*(.+)",
                                      text[start + 1:index], re.DOTALL)
                if binder is None:
                    raise ValueError("expected explicitly typed Aeneas parameters")
                names.extend(binder[1].split())
                check_term(binder[2], TYPE, "parameter type")
        elif depth == 0:
            raise ValueError("expected explicitly typed Aeneas parameters")
    if depth or len(set(names)) != len(names):
        raise ValueError("unbalanced or duplicate Aeneas parameters")
    return names


def declaration(text, keyword, name):
    anchor = re.compile(rf"(?m)^{keyword} +{re.escape(name)}(?=\s|:|$)")
    matches = list(anchor.finditer(text))
    if len(matches) != 1:
        raise ValueError(f"expected one {keyword} declaration for {name}, found {len(matches)}")
    tail = text[matches[0].end():]
    next_top_level = re.search(r"\n[^\s]", tail)
    if next_top_level:
        following = tail[next_top_level.start() + 1:]
        if not re.match(r"(?:/-|--|@\[|(?:axiom|def|theorem|end|abbrev|opaque)\s)", following):
            raise ValueError(f"unsupported continuation after {keyword} {name}")
        tail = tail[:next_top_level.start()]
    return tail.strip()


def in_namespace(text, namespace):
    start = re.compile(rf"(?m)^namespace {re.escape(namespace)}\s*$")
    end = re.compile(rf"(?m)^end {re.escape(namespace)}\s*$")
    starts, ends = list(start.finditer(text)), list(end.finditer(text))
    if len(starts) != 1 or len(ends) != 1 or starts[0].end() >= ends[0].start():
        raise ValueError(f"expected one declaration namespace {namespace}")
    return text[starts[0].end():ends[0].start()]


def select(rows, selectors, namespace, file, opaque):
    selected = []
    for selector in selectors:
        matches = [row for row in rows if selector in {
            row["rust_name"], row["lean_name"], row["lean_name"].removeprefix(f"{namespace}.")
        } and row.get("lean_file") == file]
        if len(matches) != 1:
            raise ValueError(f"expected one manifest function for {selector!r} in {file}, found {len(matches)}")
        row = matches[0]
        if not re.fullmatch(NAME, row["lean_name"]):
            raise ValueError(f"unsupported Lean function name: {row['lean_name']!r}")
        if (row.get("is_opaque") is not opaque or row.get("is_rec") is not False
                or row.get("can_diverge") is not False):
            raise ValueError(f"unsupported function flags for {selector!r}")
        if row in selected:
            raise ValueError(f"duplicate function selection: {selector!r}")
        selected.append(row)
    return selected


def external_types(rows, text):
    signatures = {}
    for row in rows:
        name = row["lean_name"]
        body = declaration(text, "axiom", name)
        if not body.startswith(":"):
            raise ValueError(f"expected an explicit arrow signature for {name}")
        *inputs, payload = split_top_level(body[1:], "→")
        input_types = [check_term(part, TYPE, "external argument type") for part in inputs]
        signatures[name] = " → ".join([*input_types, f"m {result_type(payload)}"])
    return signatures


def lift_body(body, shadowed, blocked_names, effect_parameters, fail_parameter):
    if not body.startswith("do\n"):
        raise ValueError("expected a multiline Aeneas do block")
    lines = body.splitlines(keepends=True)[1:]
    commands = [index for index, line in enumerate(lines) if line.strip()]
    if not commands:
        raise ValueError("empty Aeneas do block")
    indent = len(lines[commands[0]]) - len(lines[commands[0]].lstrip(" "))
    if indent < 1:
        raise ValueError("expected indented Aeneas statements")
    used, uses_failure = set(), False

    def bind(name):
        if name in RESERVED:
            raise ValueError(f"Aeneas binder shadows a lifted name: {name}")
        shadowed.add(name)

    def expression(text):
        check_term(text, EXPRESSION, "do expression")
        names = {name.removeprefix("_root_.") for name in NAME_TOKEN.findall(text)}
        if (names - shadowed) & blocked_names:
            raise ValueError("possibly effectful function used outside a direct effect call")

    for index in commands:
        line = lines[index]
        if not line.startswith(" " * indent) or line[indent].isspace():
            raise ValueError("unsupported nested or multiline Aeneas statement")
        stmt = line[indent:].rstrip("\n")
        pure_let = LET.fullmatch(stmt)
        if pure_let and index != commands[-1]:
            expression(pure_let[2])
            bind(pure_let[1])
            continue
        call = CALL.fullmatch(stmt)
        if call is None:
            raise ValueError(f"unsupported Aeneas do statement: {stmt!r}")
        prefix, local, name, arguments = call.groups()
        if arguments and not arguments[0].isspace():
            raise ValueError(f"unsupported Aeneas call syntax: {stmt!r}")
        if arguments.strip():
            expression(arguments.strip())
        if index == commands[-1]:
            if prefix or name not in OK | FAIL or not arguments.strip():
                raise ValueError("expected a final Aeneas Result.ok or Result.fail statement")
            uses_failure = name in FAIL
            replacement = fail_parameter if uses_failure else "pure"
        else:
            effect = name.removeprefix("_root_.")
            if effect not in effect_parameters or name.split(".")[0] in shadowed:
                raise ValueError(f"unselected or unsupported effect call: {name}")
            if local is not None:
                bind(local)
            replacement = effect_parameters[effect]
            used.add(effect)
        lines[index] = line[:indent] + (prefix or "") + replacement + arguments + ("\n" if line.endswith("\n") else "")
    return "do\n" + "".join(lines), used, uses_failure


def fresh_parameter(base, occupied):
    name, suffix = base, 2
    while name in occupied:
        name, suffix = f"{base}{suffix}", suffix + 1
    occupied.add(name)
    return name


def lift_function(row, generated, namespace, signatures, blocked_names):
    name = row["lean_name"].removeprefix(f"{namespace}.")
    if name == row["lean_name"]:
        raise ValueError(f"manifest function is outside {namespace}: {name}")
    original = declaration(generated, "def", name)
    # Aeneas emits the definition separator after the parameters and Result type.
    head, separator, body = original.partition(":=")
    if not separator:
        raise ValueError(f"missing body for {name}")
    header = split_top_level(head, ":")
    if len(header) != 2:
        raise ValueError(f"expected one explicit return type for {name}")
    binders, returned = header
    locals_ = set(parameters(binders))
    if locals_ & RESERVED or "m" in identifiers(original):
        raise ValueError(f"conflicting name in Aeneas function {name}")
    returned = result_type(returned)
    occupied = identifiers(original + "\n" + "\n".join(signatures.values()))
    effect_parameters = {
        external: fresh_parameter(external.replace(".", "_") + "Effect", occupied)
        for external in signatures
    }
    fail_parameter = fresh_parameter("failEffect", occupied)
    lifted_body, used, uses_failure = lift_body(
        body.lstrip(), locals_, blocked_names, effect_parameters, fail_parameter,
    )
    if not used:
        raise ValueError(f"selected function calls no selected external: {name}")
    effects = [external for external in signatures if external in used]
    lifted, theorem = f"{name}M", f"{name}M_source"
    definitions = [f"def {lifted} {{m : Type → Type}} [Monad m]"]
    definitions += [f"  ({effect_parameters[effect]} : {signatures[effect]})" for effect in effects]
    if uses_failure:
        definitions.append(f"  ({fail_parameter} : Aeneas.Std.Error → m {returned})")
    if binders:
        definitions.append(f"  {binders}")
    definitions += [f"  : m {returned} := {lifted_body}", "", f"theorem {theorem} :"]
    original_effects = [f"_root_.{effect}" for effect in effects]
    if uses_failure:
        original_effects.append("Aeneas.Std.Result.fail")
    definitions.append(f"  {lifted} (m := Aeneas.Std.Result) {' '.join(original_effects)} = {name} := rfl")
    return "\n".join(definitions), {
        "rust_name": row["rust_name"], "source": row["lean_name"], "lifted": f"{namespace}.{lifted}",
        "source_theorem": f"{namespace}.{theorem}", "externals": effects, "lifts_failure": uses_failure,
    }


def lift_effects(output: Path, package: str, selections: list[str], externals: list[str]) -> dict:
    """Generate effect-polymorphic wrappers and original-Result specialization theorems.

    Select exact Rust names or Lean names relative to the generated Code namespace.
    Accept explicit first-order parameters, named external Result calls, pure lets,
    and a final Result.ok or Result.fail. The caller checks the generated module with Lake.
    """
    if not PACKAGE.fullmatch(package) or not selections or not externals:
        raise ValueError("effect lifting requires a valid package, source selection, and external selection")
    namespace = f"{package}.Code"
    path = f"{package}/Code"
    funs, template = f"{path}/Funs.lean", f"{path}/FunsExternal_Template.lean"
    manifest = json.loads((output / "translation.json").read_text(encoding="utf-8"))
    rows = manifest.get("functions") if isinstance(manifest, dict) else None
    if not isinstance(rows, list) or not all(
        isinstance(row, dict) and isinstance(row.get("rust_name"), str)
        and isinstance(row.get("lean_name"), str)
        for row in rows
    ):
        raise ValueError("invalid Aeneas function manifest")
    targets = select(rows, selections, namespace, funs, False)
    external_rows = select(rows, externals, namespace, template, True)
    signatures = external_types(external_rows, (output / template).read_text(encoding="utf-8"))
    blocked_names = {
        name for row in rows
        if row.get("is_opaque") is True or row.get("can_fail") is not False or row.get("can_diverge") is not False
        for name in (row["lean_name"], row["lean_name"].removeprefix(f"{namespace}."))
    }
    generated = in_namespace((output / funs).read_text(encoding="utf-8"), namespace)
    declarations, functions = [], []
    taken = {row["lean_name"] for row in rows}
    taken.update(f"{namespace}.{name}" for name in re.findall(
        rf"(?m)^(?:axiom|def|theorem|abbrev|opaque) +({NAME})(?=\s|:|$)", generated,
    ))
    for row in targets:
        try:
            decl, function = lift_function(row, generated, namespace, signatures, blocked_names)
        except ValueError as error:
            raise ValueError(f"could not lift {row['lean_name']}: {error}") from error
        names = {function["lifted"], function["source_theorem"]}
        if names & taken:
            raise ValueError(f"effect declarations already exist: {', '.join(sorted(names & taken))}")
        taken.update(names)
        declarations.append(decl)
        functions.append(function)
    unused = signatures.keys() - {effect for function in functions for effect in function["externals"]}
    if unused:
        raise ValueError(f"selected external functions were unused: {', '.join(sorted(unused))}")
    relative = f"{path}/Effects.lean"
    prelude = (
        f"import {namespace}.Funs\n\n"
        f"open Aeneas Aeneas.Std Result ControlFlow Error\n\nnoncomputable section\n\nnamespace {namespace}"
    )
    if (output / relative).exists():
        raise ValueError(f"effect module already exists: {relative}")
    with (output / relative).open("x", encoding="utf-8") as destination:
        destination.write("\n\n".join([prelude, *declarations, f"end {namespace}"]) + "\n")
    return {"module": f"{namespace}.Effects", "file": relative, "functions": functions}
