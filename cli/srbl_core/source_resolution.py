"""Bind ABI methods to local Rust bodies for inference, never as proof evidence.

Prefer a single Charon dispatcher target. Without one, follow literal module
declarations and accept only a unique contractimpl method in that graph.
Never treat a trait declaration, generated wrapper or macro payload as a body.
"""
from bisect import bisect_right
from hashlib import sha256
import json
import os
from pathlib import Path
import re

from .infer import _CLOSE, _IDENT, _Unsupported, _check, _spans


def receipt(row):
    """Retain the source pins and location but no raw Rust text."""
    return {k: v for k, v in row.items() if k not in ("source", "method")}


def _hash(text):
    return sha256(text.encode()).hexdigest()


def _open(reason, **location):
    return dict(status="open", diagnostics=[reason], **location)


_SCALARS = {"u32", "u64", "u128", "i32", "i64", "i128", "bool", "Address", "Bytes",
            "String", "Symbol", "U256", "I256", "Timepoint", "Duration"}


def _compatible(tokens, abi_type):
    """Check directly spelled scalars. Rust aliases need the compiled ABI."""
    if tokens and tokens[-1] in _SCALARS and all(t not in tokens for t in ("<", "(", ",")):
        return tokens[-1].lower() == abi_type
    return True


class _File:
    def __init__(self, path, workspace):
        self.file = path.relative_to(workspace).as_posix()
        self.text = path.read_bytes().decode("utf-8")
        self.digest = _hash(self.text)
        self.starts = [0] + [m.end() for m in re.finditer("\n", self.text)]
        self.spans = list(_spans(self.text))
        self.tokens = [token for token, _, _ in self.spans]
        self.end = {}
        stack = []
        for i, t in enumerate(self.tokens):
            if t in _CLOSE:
                stack.append(i)
            elif t in _CLOSE.values():
                _check(stack and _CLOSE[self.tokens[stack[-1]]] == t)
                self.end[stack.pop()] = i
        _check(not stack)
        self.methods = []
        self.macros = []
        self.modules = []
        self.includes = []
        self._scope(0, len(self.tokens), (), True)

    def _line(self, i):
        return bisect_right(self.starts, self.spans[i][1])

    def _text(self, i, j):
        return self.text[self.spans[i][1]:self.spans[j][2]]

    def _literal_path(self, i):
        literal = self._text(i, i)
        raw = re.fullmatch(r'r(#*)"(.*)"\1', literal, re.S)
        path = raw[2] if raw else json.loads(literal)
        _check(path and not Path(path).is_absolute())
        return path

    def _signature(self, i, body, abi):
        """Compare ABI fields, ignoring commas inside generic and tuple types."""
        t, stop = self.tokens, self.end[i]
        args, part, depth, env = [], [], 0, False
        j = i + 1
        while j <= stop:
            if j == stop or (not depth and t[j] == ","):
                if part:
                    if part[0] == "mut":
                        part = part[1:]
                    if len(part) < 3 or part[1] != ":":
                        return False
                    if not env and not args and part[-1] == "Env":
                        env = True
                    else:
                        args.append((part[0], part[2:]))
                part = []
            else:
                depth += (t[j] == "<") - (t[j] == ">")
                part.append(t[j])
                j = self.end.get(j, j)
            j += 1
        if [name for name, _ in args] != [entry["name"] for entry in abi["inputs"]]:
            return False
        for (_, arg), entry in zip(args, abi["inputs"]):
            if not _compatible(arg, entry.get("type")):
                return False
        output = t[stop+1:body]
        # A method-level where clause constrains the implementation, not
        # the ABI return type. The original source and digest retain it.
        if "where" in output:
            output = output[:output.index("where")]
        if output[:1] == ["->"]:
            output = output[1:]
        values = abi["outputs"]
        if not output or output == ["(", ")"]:
            return not values
        # The SDK ABI may encode failures separately from Result<T, Error>.
        return "Result" in output or len(values) == 1 and _compatible(output, values[0])

    def _scope(self, i, stop, modules, enabled, impl=None, directories=()):
        """Walk items, skipping delimited token trees instead of searching their contents."""
        t, attrs = self.tokens, []
        aliases = {"contractimpl"}
        sdk_paths = {"soroban_sdk"}
        while i < stop:
            if t[i] == "#":
                mark = i + 1
                if t[mark] == "!":
                    mark += 1
                if t[mark] == "[":
                    end = self.end[mark]
                    attrs.append(t[mark+1:end])
                    i = end + 1
                    continue
            start = i
            public = t[i] == "pub"
            if public:
                i += 1
                if t[i] == "(":
                    i = self.end[i] + 1
                    public = False
            active = enabled and not any(a[:1] in (["cfg"], ["cfg_attr"]) for a in attrs)
            j = i
            while j < stop and t[j] not in (";", "{"):
                if j > i and t[j-1] == "!" and t[j] in ("(", "["):
                    self.macros.append((start, self.end[j]))
                j = self.end.get(j, j) + 1
            if j == stop:
                break
            block = t[j] == "{"
            last = self.end[j] if block else j
            if t[i] == "use" and active and impl is None:
                # An SDK namespace alias is local to this module. Only
                # direct imports are trusted, never nested re-exports.
                path = i + 1 + (t[i+1] == "::")
                if t[path] == "soroban_sdk" and j == path+3 and t[path+1] == "as":
                    if _IDENT.fullmatch(t[path+2]):
                        sdk_paths.add(t[path+2])
                elif t[path] in sdk_paths and t[path+1] == "::":
                    if block and j == path+2:
                        pos = j + 1
                        while pos < last:
                            if (t[pos:pos+2] in (["contractimpl", "as"], ["self", "as"]) and
                                    _IDENT.fullmatch(t[pos+2]) and t[pos+3] in (",", "}")):
                                (aliases if t[pos] == "contractimpl" else sdk_paths).add(t[pos+2])
                            while pos < last and t[pos] != ",":
                                pos = self.end.get(pos, pos) + 1
                            pos += 1
                    elif (t[path+2:path+4] == ["contractimpl", "as"] and j == path+5
                          and _IDENT.fullmatch(t[path+4])):
                        aliases.add(t[path+4])
            elif t[i:j] == ["include", "!", "(", "<literal>", ")"] and active and impl is None:
                self.includes.append((modules, self._literal_path(i+3)))
            elif t[i] == "mod" and j == i + 2 and _IDENT.fullmatch(t[i+1]) and impl is None:
                name = t[i+1]
                path = None
                paths = [a for a in attrs if a[:1] == ["path"]]
                if active and paths:
                    attr = paths[0]
                    _check(len(paths) == 1 and attr == ["path", "=", "<literal>"])
                    # Locate the literal in this item's own path attribute.
                    k = next(k for k in range(i-1, 1, -1) if t[k-2:k+1] == attr)
                    path = self._literal_path(k)
                if block:
                    self._scope(j+1, last, modules + (name,), active,
                                directories=directories + (path,))
                elif active:
                    self.modules.append((modules, directories, name, path))
            elif block and t[i] == "impl" and impl is None:
                contract = any((len(a) == 1 and a[0] in aliases) or
                               (len(a) == 3 and a[0] in sdk_paths and a[1:] == ["::", "contractimpl"])
                               for a in attrs)
                # Ignore higher-ranked "for" bounds inside impl<T: ...>
                # and in trailing where clauses when identifying trait impls.
                depth, trait = 0, False
                for token in t[i+1:j]:
                    if not depth and token == "where":
                        break
                    if not depth and token == "for":
                        trait = True
                    depth += (token == "<") - (token == ">")
                self._scope(j+1, last, modules, active and contract, trait)
            elif block and impl is not None and (public or impl) and t[i] == "fn" and t[i+2] == "(":
                self.methods.append((t[i+1], start, last, i+2, j, modules, active, impl))
            elif block and "!" in t[i:j]:
                self.macros.append((start, last))
            attrs = []
            i = last + 1

    def matches(self, abi, prefix, line=None):
        for name, first, last, args, body, suffix, active, trait in self.methods:
            if name != abi["name"] or not self._signature(args, body, abi):
                continue
            if line is None and not active:
                continue
            if line is not None and not self._line(first) <= line <= self._line(body):
                continue
            method = self._text(first, last)
            parser_text = ("pub " if self.tokens[first] == "fn" else "") + method
            yield dict(status="resolved", file=self.file, line=self._line(first), end_line=self._line(last),
                       module="::".join(prefix if line is not None else prefix + suffix), trait_impl=trait,
                       method=method, source="\n" * (self._line(first) - 1) + parser_text,
                       source_sha256=self.digest, method_sha256=_hash(method),
                       evidence="charon" if line is not None else "contractimpl", diagnostics=[])


class _Package:
    def __init__(self, workspace, package, project):
        self.workspace = Path(workspace).resolve(strict=True)
        self.root = self.workspace / project["source"]
        self.directory = (self.workspace / project.get("contract", "Cargo.toml")).parent.resolve()
        _check(self.directory.is_relative_to(self.workspace))
        self.prefix = (package.replace("-", "_"),)
        self.cache = {}
        self.graph = None

    def file(self, path):
        resolved = path.resolve(strict=True)
        _check(Path(os.path.abspath(path)) == resolved and resolved.suffix == ".rs"
               and resolved.is_relative_to(self.directory))
        if resolved not in self.cache:
            self.cache[resolved] = _File(resolved, self.workspace)
        return self.cache[resolved]

    def _modules(self):
        pending = [(self.root, self.prefix, self.root.parent)]
        graph = []
        while pending:
            path, prefix, base = pending.pop()
            _check(len(graph) < 512 and len(prefix) <= 64)
            rust = self.file(path)
            graph.append((rust, prefix))
            for inline, hint in rust.includes:
                child = path.parent / hint
                pending.append((child, prefix + inline, child.parent))
            for inline, directories, name, hint in rust.modules:
                # The first explicit path in a file is file-relative, even in foo.rs.
                # Once inside an inline module, paths use its selected directory.
                directory = path.parent if directories and directories[0] else base
                for module, override in zip(inline, directories):
                    directory /= override or module
                if hint is not None:
                    child = (directory if inline else path.parent) / hint
                    next_base = child.parent
                else:
                    options = [directory / (name + ".rs"), directory / name / "mod.rs"]
                    found = [p for p in options if p.is_file()]
                    _check(len(found) == 1)
                    child, = found
                    next_base = directory / name
                pending.append((child, prefix + inline + (name,), next_base))
        return graph

    def resolve(self, ep):
        abi = ep["abi"]
        _check(abi["name"] == ep["name"] and _IDENT.fullmatch(ep["name"]))
        roots = ep.get("generated_roots", [])
        if roots:
            if len(roots) != 1:
                return _open("ambiguous dispatcher targets")
            origin, = roots
            if not origin.get("local") or not origin.get("body_available"):
                return _open("dispatcher target has no local implementation")
            line = origin["line"]
            path = origin["path"].split("::")
            _check(len(path) >= 2 and path[0] == self.prefix[0] and path[-1] == ep["name"])
            _check(type(line) is int and line > 0 and not Path(origin["file"]).is_absolute())
            rust = self.file(self.workspace / origin["file"])
            matches = list(rust.matches(abi, tuple(path[:-1]), line))
            if not matches:
                for first, last in rust.macros:
                    if rust._line(first) <= line <= rust._line(last):
                        return _open("dispatcher points to a macro, literal method unavailable",
                                     file=rust.file, source_sha256=rust.digest, line=rust._line(first),
                                     end_line=rust._line(last), macro_sha256=_hash(rust._text(first, last)),
                                     evidence="macro")
                return _open("dispatcher span and ABI do not identify a method",
                             file=rust.file, source_sha256=rust.digest, line=line)
        else:
            if self.graph is None:
                self.graph = self._modules()
            matches = [m for rust, prefix in self.graph for m in rust.matches(abi, prefix)]
        if len(matches) != 1:
            return _open("no unique contract implementation for ABI endpoint")
        return matches[0]


def resolve(scan):
    """Return one advisory source location per ABI target, retaining unresolved cases."""
    result = {}
    for package, project in scan["packages"].items():
        context = None
        for ep in project["endpoints"]:
            target = package + "::" + ep["name"]
            if target in result:
                result[target] = _open("duplicate ABI endpoint")
                continue
            try:
                if context is None:
                    context = _Package(scan["workspace"], package, project["project"])
                result[target] = context.resolve(ep)
            except (_Unsupported, OSError, ValueError, IndexError, TypeError, KeyError, RuntimeError,
                    StopIteration, AttributeError):
                result[target] = _open("invalid or unavailable local Rust module or method")
    return result
