"""Resolve typed tail calls from a pinned, unambiguous local helper graph.

Only forwarders with positional identifier arguments qualify. This supplies
advisory effects. It never substitutes a helper into native proof evidence.
"""
from hashlib import sha256
import re

from . import storage_effects
from .execution import require
from .infer import _check, _spans, _tokens, _Unsupported
from .protocol import _args


def _parts(text):
    tokens = list(_tokens(text))
    i = tokens.index("fn")
    _check(tokens[i + 2] == "(" and tokens[-1] == "}")
    args, end = _args(tokens, i + 2)
    start = tokens.index("{", end + 1)
    names = {}
    for arg in args:
        match = re.fullmatch(r"([a-zA-Z_]\w*):&?(Env|Address|[ui](?:32|64|128))", arg)
        _check(match and match[1] not in names)
        names[match[1]] = match[2]
    _check(names and list(names.values())[0] == "Env")
    return tokens[:start], names, tokens[end+1:start], tokens[start+1:-1]


def _tail(body, bindings, types, output):
    """Peel immutable argument aliases and require the exact result as the tail."""
    names = bindings.copy()
    for _ in range(32):
        if body[0] != "let":
            break
        end = body.index(";")
        eq = body.index("=")
        alias = body[1]
        _check(eq in (2, 4, 5) and eq < end and re.fullmatch(r"[a-zA-Z_]\w*", alias)
               and alias != "_" and alias not in names)
        annotation = body[2:eq]
        _check(not annotation or annotation[0] == ":")
        value = body[eq+1:end]
        rest = body[end+1:]
        if "(" in value:
            _check(output and (not annotation or annotation[1:] == output[1:]))
            _check(rest in ([alias], ["return", alias], ["return", alias, ";"]))
            return value, names
        if value[:1] == ["&"]:
            value = value[1:]
        _check(len(value) == 1 and value[0] in names)
        root = names[value[0]]
        _check(not annotation or annotation[1:] in ([types[root]], ["&", types[root]]))
        names[alias] = root
        body = rest
    explicit = body[:1] == ["return"]
    if explicit:
        body = body[1:]
    if body[-1:] == [";"]:
        _check(explicit or not output)
        body = body[:-1]
    return body, names


def forwarded(source, name, closure):
    """Return a renamed terminal inventory and its call chain, or decline."""
    if closure.get("status") != "complete" or not closure.get("helpers"):
        return None
    try:
        head, types, output, body = _parts(source)
        current = closure["root"]["path"]
        bindings = {k: k for k in types}
        chain = []
        seen = {current}
        for _ in range(16):
            body, bindings = _tail(body, bindings, types, output)
            call = body.index("(")
            _check(call > 0 and all(x == "::" if i % 2 else re.fullmatch(r"\w+", x)
                                    for i, x in enumerate(body[:call])) and call % 2)
            args, end = _args(body, call)
            _check(end + 1 == len(body))
            matches = [h for h in closure["helpers"] if current in h["called_by"]
                       and h["path"].split("::")[-1] == body[call-1]]
            _check(len(matches) == 1)
            helper = matches[0]
            current = helper["path"]
            _check(current not in seen)
            seen.add(current)
            text = helper["source"]
            require(sha256(text.encode()).hexdigest() == helper["sha256"], "changed storage helper")
            _, formals, ret, body = _parts(text)
            _check(ret == output and len(args) == len(formals))
            renamed = {}
            for formal, arg in zip(formals, args):
                arg = arg.removeprefix("&")
                _check(arg in bindings and types[bindings[arg]] == formals[formal])
                renamed[formal] = bindings[arg]
            bindings = renamed
            chain.append(dict(path=current, citation=helper["citation"], sha256=helper["sha256"],
                              arguments=bindings))
            # Never rename field, variant or method selectors. The typed parser
            # rejects shadowed arguments and duplicate locals in the new scope.
            if any(t in bindings and i and body[i-1] in (".", "::") for i, t in enumerate(body)):
                return None
            if any(t == "let" and body[i+1+(body[i+1] == "mut")] in (bindings.keys() | types.keys())
                   for i, t in enumerate(body)):
                return None
            renamed_body = [bindings.get(t, t) for t in body]
            flattened = " ".join([*head, "{", *renamed_body, "}"])
            analysis = storage_effects.extract(flattened, [name], address_keys=True)
            if analysis["status"] == "supported":
                _check(len(closure["helpers"]) == len(chain))
                return analysis, chain
    except (_Unsupported, IndexError, KeyError, ValueError, TypeError):
        return None
    return None


def observations(closure):
    """Cite reachable storage sites even if no complete transition can be built.

    Retain one path per definition. Multiple calls and branches are not an
    ordered trace, so local expressions remain in their declaring scope.
    """
    from .protocol_flows import _observations

    root = (closure.get("root") or {}).get("path")
    if not root or closure.get("status") not in {"complete", "partial"}:
        return []
    children = {}
    for helper in closure.get("helpers", []):
        for caller in helper.get("called_by", []):
            children.setdefault(caller, []).append(helper)
    pending = [(root, [])]
    seen, result = {root}, []
    for caller, prefix in pending:
        for helper in children.get(caller, []):
            name = helper["path"]
            if name in seen:
                continue
            seen.add(name)
            path = prefix + [name]
            pending.append((name, path))
            text = helper.get("source")
            if not text:
                continue
            require(sha256(text.encode()).hexdigest() == helper["sha256"], "changed storage helper")
            for pos, kind, predicate, *_ in _observations(text):
                if kind != "storage":
                    continue
                line = helper["line"] + text.count("\n", 0, pos)
                result.append(dict(path=path, location=f"{helper['file']}#L{line}",
                                   sha256=helper["sha256"], scope="reachable_site", effect=predicate))
    return result


# Inline expansion for the extended inventory. Only helpers whose reachable
# bodies touch storage are spliced, so every ledger access is parsed at its
# call site. Other local calls stay opaque and are classified below.
_KEYWORDS = {"let", "mut", "fn", "pub", "return", "if", "else", "match", "for", "while", "loop", "as",
             "true", "false", "self", "Self", "crate", "super", "move", "ref", "in", "impl", "where"}
_STORAGE_HANDLES = {"Persistent", "Temporary", "Instance"}


def _returns_result(head):
    """An endpoint declared `-> Result<…>` (contracterror outputs)."""
    if "->" not in head:
        return False
    out = head[head.index("->") + 1:]
    if out[:3] == ["soroban_sdk", "::", "Result"] or out[:5] == ["core", "::", "result", "::", "Result"]:
        return True
    return out[:1] == ["Result"]


def _err_guard(statement):
    """`if C { return Err(..) [;] }` with no else: the condition C, else None."""
    if statement[:1] != ["if"] or "{" not in statement:
        return None
    open_ = statement.index("{")
    close_ = _block(statement, open_)
    if close_ != len(statement) - 1:
        return None
    arm = statement[open_ + 1:close_]
    if arm[-1:] == [";"]:
        arm = arm[:-1]
    if arm[:3] != ["return", "Err", "("] or _close(arm, 2) != len(arm) - 1:
        return None
    condition = statement[1:open_]
    return condition if condition else None


def result_success_path(body):
    """The success path of an endpoint returning `Result<T, E>`.

    A contract call that returns `Err` fails and the host rolls back every
    effect, so a draft about one successful call sees only the `Ok` path:
    `if C { return Err(..); }` becomes the guard `assert!(!(C))`, and the
    tail `Ok(v)` (or a final `return Ok(v);`) becomes `v`. Any other `Err`,
    `Ok` or `?` is outside this subset and fails closed.
    """
    statements, tail = _statements(body)
    if not tail and statements and statements[-1][:1] == ["return"]:
        tail = statements[-1][1:]
        statements = statements[:-1]
    out = []
    for statement in statements:
        condition = _err_guard(statement)
        if condition is not None:
            out.append(["assert", "!", "(", "!", "("] + condition + [")", ")"])
            continue
        if "Err" in statement or "Ok" in statement:
            raise _Unsupported("Err or Ok outside a leading `if … { return Err(…) }` guard and the Ok tail")
        out.append(statement)
    if "?" in [t for s_ in out for t in s_] + tail:
        raise _Unsupported("`?` on a Result needs the Err paths of the callee")
    if tail[:2] == ["Ok", "("] and _close(tail, 1) == len(tail) - 1:
        value = tail[2:-1]
        tail = [] if value == ["(", ")"] else value
    else:
        raise _Unsupported("a Result endpoint must end in Ok(…)")
    if "Err" in tail or "Ok" in tail:
        raise _Unsupported("Err or Ok inside the Ok value")
    return [t for s_ in out for t in s_ + [";"]] + tail


def _statements(tokens):
    """Split a block body at top-level semicolons; the last part is the tail.

    A block statement (`if … { } else { }`, `while`, `for`, `loop`) ends at its
    closing brace when no `else` follows, as Rust allows without a semicolon.
    """
    parts, current, depth = [], [], 0
    for i, token in enumerate(tokens):
        if token in ("(", "[", "{"):
            depth += 1
        elif token in (")", "]", "}"):
            depth -= 1
            _check(depth >= 0)
        if token == ";" and not depth:
            parts.append(current)
            current = []
            continue
        current.append(token)
        if (token == "}" and not depth and current[:1] in (["if"], ["while"], ["for"], ["loop"])
                and tokens[i + 1:i + 2] != ["else"] and i + 1 < len(tokens)):
            parts.append(current)
            current = []
    _check(depth == 0)
    return parts, current


def _block(tokens, open_index):
    depth = 0
    for i in range(open_index, len(tokens)):
        if tokens[i] == "{":
            depth += 1
        elif tokens[i] == "}":
            depth -= 1
            if not depth:
                return i
    raise _Unsupported


def _signature(tokens):
    """Formal names, the body and the head of one free function definition."""
    i = tokens.index("fn")
    _check(tokens[i + 2:i + 3] == ["("])
    formals, end = _formals(tokens, i + 2)
    start = tokens.index("{", end + 1)
    close = _block(tokens, start)
    _check(close == len(tokens) - 1)
    return formals, tokens[:start], tokens[start + 1:close]


def _formals(tokens, open_index):
    """Bound names of a `(name: Type, mut name: Type)` list, split at top-level commas."""
    names, current, depth = [], [], 0
    for i in range(open_index + 1, len(tokens)):
        token = tokens[i]
        if not depth and token in (",", ")"):
            if current in (["self"], ["&", "self"], ["&", "mut", "self"], ["mut", "self"]):
                # A method receiver binds `self`.
                _check(not names)
                names.append("self")
            elif current:
                at = 1 if current[0] == "mut" else 0
                _check(len(current) > at + 2 and current[at + 1] == ":"
                       and re.fullmatch(r"[a-zA-Z_]\w*", current[at]) and current[at] not in names)
                names.append(current[at])
            if token == ")":
                return names, i
            current = []
            continue
        if token in ("(", "[", "{", "<"):
            depth += 1
        elif token in (")", "]", "}", ">"):
            depth -= 1
        current.append(token)
    raise _Unsupported


def _storage_formals(tokens):
    """Formal names whose declared type is a Soroban storage handle."""
    i = tokens.index("fn")
    open_index = tokens.index("(", i + 2)
    names = set()
    current, depth = [], 0
    for token in tokens[open_index + 1:]:
        if not depth and token in (",", ")"):
            if current:
                at = 1 if current[0] == "mut" else 0
                if len(current) > at + 2 and current[at + 1] == ":" and (
                        _STORAGE_HANDLES & set(current[at + 2:])):
                    names.add(current[at])
            if token == ")":
                return names
            current = []
            continue
        if token in ("(", "[", "{", "<"):
            depth += 1
        elif token in (")", "]", "}", ">"):
            depth -= 1
        current.append(token)
    raise _Unsupported


def _renamable(tokens, i):
    """An identifier use, never a selector, a path segment or a struct-literal label."""
    before = tokens[i - 1] if i else ""
    after = tokens[i + 1] if i + 1 < len(tokens) else ""
    if before in (".", "::") or after == "::" or after == "!":
        return False
    return not (after == ":" and before in ("{", ","))


def _rename(tokens, mapping):
    """Rename identifier uses; a mapping value may be a token list (e.g. a member path)."""
    out = []
    for i, t in enumerate(tokens):
        value = mapping.get(t, t) if _renamable(tokens, i) else t
        out.extend(value if isinstance(value, list) else [value])
    return out


def _shorthand(tokens):
    """`S { a, b: c }` → `S { a: a, b: c }`, so renaming never changes a field label."""
    out, stack = [], []
    for i, t in enumerate(tokens):
        if t == "{":
            # `T {` is a literal unless T is a type in a signature or an item header.
            stack.append(bool(i and re.fullmatch(r"[A-Z]\w*", tokens[i - 1])
                              and tokens[i - 2:i - 1] not in (["->"], ["impl"], ["struct"], ["enum"], ["for"],
                                                              ["trait"], ["union"], ["mod"], [":"])))
        elif t == "}" and stack:
            stack.pop()
        literal = stack and stack[-1] and t not in ("{", "}")
        if (literal and re.fullmatch(r"[a-z_]\w*", t) and tokens[i - 1] in ("{", ",")
                and tokens[i + 1:i + 2] in ([","], ["}"])):
            out.extend([t, ":", t])
        else:
            out.append(t)
    return out


def _declared_all(statement):
    """Names a top-level let introduces: one, or each of a flat tuple pattern."""
    if statement[:1] != ["let"]:
        return []
    if statement[1:2] == ["("]:
        close = statement.index(")")
        names = [t for t in statement[2:close] if t not in (",", "mut")]
        _check(names and all(re.fullmatch(r"[a-zA-Z_]\w*", n) and n != "_" for n in names))
        return names
    return [_declared(statement)]


def _declared(statement):
    """The name a top-level let introduces, or None (also for a tuple pattern)."""
    if statement[:1] != ["let"] or statement[1:2] == ["("]:
        return None
    at = 2 if statement[1:2] == ["mut"] else 1
    _check(len(statement) > at and re.fullmatch(r"[a-zA-Z_]\w*", statement[at]) and statement[at] != "_")
    return statement[at]


def _fresh(name, taken):
    n = 1
    while f"{name}__{n}" in taken:
        n += 1
    return f"{name}__{n}"


def _unshadow(formals, statements, tail):
    """Give every top-level let a unique name; later uses follow the newest binding."""
    taken, mapping, out = set(formals), {}, []
    words = {t for s in statements for t in s} | set(tail)
    for statement in statements:
        name = _declared(statement)
        renamed = _rename(statement, mapping)
        if name is not None:
            fresh = name if name not in taken else _fresh(name, taken | words)
            taken.add(fresh)
            words.add(fresh)
            mapping[name] = fresh
            at = 2 if statement[1:2] == ["mut"] else 1
            renamed[at] = fresh
        out.append(renamed)
    return out, _rename(tail, mapping)


# `#[contractevent]` expands to generated `publish` and `spec_shaking_marker`
# declarations that Charon reports as unresolved spans.
_EVENT_DECLARATION = re.compile(r"[\w:]+::(?:publish|spec_shaking_marker): generated or unsupported declaration at .+")


# Token interfaces whose `transfer`/`transfer_from`/`balance`/`approve` move or
# read custody exactly. Matched against the impl self type of each LLBC call.
_TOKEN_TYPES = ("soroban_sdk::token::TokenClient", "soroban_sdk::token::StellarAssetClient")
_TOKEN_PREFIXES = ("stellar_tokens::fungible::",)
_CLIENT_SITE = re.compile(r"(?:.*::)?\{([\w:]+)\}::(\w+)")
TOKEN_CLIENT = "__srbl_token_client"
TOKEN_METHOD = "__srbl_token__"


def _token_type(name):
    return name in _TOKEN_TYPES or name.startswith(_TOKEN_PREFIXES)


def client_site(callee):
    """(client type, method) of a call on a `*Client` inherent impl or a raw invoke, else None."""
    match = _CLIENT_SITE.fullmatch(callee)
    if match and match[1].split("::")[-1].endswith("Client"):
        return match[1], match[2]
    if callee.endswith(("::invoke_contract", "::try_invoke_contract")):
        return "invoke_contract", callee.rsplit("::", 1)[1]
    return None


def _lines(text, first):
    """Source line of each normalized token of text, whose first character is on line `first`."""
    return [first + text.count("\n", 0, start) for _, start, _ in _spans(text)]


def _close(tokens, open_index):
    depth = 0
    for i in range(open_index, len(tokens)):
        depth += tokens[i] in ("(", "[", "{")
        depth -= tokens[i] in (")", "]", "}")
        if not depth:
            return i
    return None


class Helpers:
    """Content-pinned local helpers of one complete closure, indexed by final path segment."""


def closure_gaps(closure, guarded=False, runner=None):
    """(usable, event gaps, other gaps) of a closure for storage effects.

    A partial closure whose only gaps are generated event declarations is
    usable: events publish and write no storage. With guarded, the root's own
    generated declaration (its resolved guard attribute, stated separately as
    a guard assumption) is accounted for too. Every other gap declines.
    """
    gaps = closure.get("unresolved", [])
    root = (closure.get("root") or {}).get("path")
    own = f"{root}: generated or unsupported declaration at "

    def accounted(gap):
        # In leg mode, the batch runner's single unresolved call is the leg analyzed in its place.
        return (_EVENT_DECLARATION.fullmatch(gap) or guarded and root and gap.startswith(own)
                or runner is not None and (gap == f"{runner}: 1 unresolved calls" or root and re.match(
                    re.escape(root) + r"::call(?:_mut|_once)?: generated or unsupported declaration at ", gap)))

    events = [g for g in gaps if accounted(g)]
    others = [g for g in gaps if not accounted(g)]
    usable = closure.get("status") == "complete" or (closure.get("status") == "partial" and bool(events)
                                                     and not others)
    return usable, events, others


class Helpers:
    """Content-pinned local helpers of one usable closure, indexed by final path segment."""

    def __init__(self, closure, guarded=False, runner=None):
        _check(closure_gaps(closure, guarded, runner)[0])
        helpers = closure.get("helpers", [])
        require(isinstance(helpers, list) and all(
            isinstance(h, dict) and isinstance(h.get("source"), str) and isinstance(h.get("path"), str)
            and isinstance(h.get("sha256"), str) and isinstance(h.get("citation"), str)
            and isinstance(h.get("called_by"), list) for h in helpers), "malformed helper closure")
        self.by_name, self.children, self.sources, self.storage_formals = {}, {}, {}, {}
        root = (closure.get("root") or {}).get("path")
        _check(isinstance(root, str))
        self.sites = {root: closure.get("root_call_sites", [])}
        for helper in helpers:
            self.sites[helper["path"]] = helper.get("call_sites", [])
        # Every call on a client in the closure; custody needs each one typed.
        self.client_sites = {(path, s["line"], s["end_line"], s["callee"]) for path, sites in self.sites.items()
                             for s in sites if client_site(s["callee"]) and client_site(s["callee"])[1] != "new"}
        self.marked = {}
        external = closure.get("external", [])
        require(isinstance(external, list) and all(isinstance(e, str) for e in external), "malformed helper closure")
        self.external = set(external)
        for helper in helpers:
            text = helper["source"]
            require(sha256(text.encode()).hexdigest() == helper["sha256"], "changed storage helper")
            self.by_name.setdefault(helper["path"].split("::")[-1], []).append(helper)
            tokens = list(_tokens(text))
            self.sources[helper["path"]] = tokens
            self.storage_formals[helper["path"]] = _storage_formals(tokens)
            for caller in helper["called_by"]:
                self.children.setdefault(caller, []).append(helper["path"])
        self.tags = {}

    def resolve(self, name, qualifier=None, caller=None, method=False):
        """The local helper a call names. `T::name` needs LLBC evidence of an impl of T.

        Charon helper paths drop impl segments, so a bare final-segment match
        could bind `PoolState::from` to an unrelated local `from`. A qualified
        call resolves only through an LLBC call site whose callee is a method
        of an impl with self type T (or a module path ending in T).
        """
        if qualifier is None or not re.fullmatch(r"[A-Z]\w*", qualifier):
            found = self.lookup(name)
            if found is None and caller is not None:
                # Ambiguous by name: the caller's own LLBC call decides, an impl method for
                # `recv.name(..)`, a free `…::name` otherwise.
                paths = set()
                for site in self.sites.get(caller, []):
                    match = re.fullmatch(r"(.*)::\{[\w:]+\}::" + re.escape(name), site["callee"])
                    if method and match:
                        paths.add(match[1] + "::" + name)
                    elif not method and site["callee"].endswith("::" + name) and "{" not in site["callee"]:
                        paths.add(site["callee"])
                candidates = [h for h in self.by_name.get(name, []) if h["path"] in paths]
                found = candidates[0] if len(candidates) == 1 and len(paths) == 1 else None
            return found
        found = set()
        for sites in self.sites.values():
            for site in sites:
                match = re.fullmatch(r"(.*)::\{([\w:]+)\}::" + re.escape(name), site["callee"])
                if match and match[2].split("::")[-1] == qualifier:
                    found.add(site["callee"])
        # Exact impl-qualified paths first; impl-less paths only when they are unambiguous.
        exact = [h for h in self.by_name.get(name, []) if h.get("qualified") in found]
        if exact:
            return exact[0] if len(exact) == 1 else None
        stripped = {re.sub(r"::\{[\w:]+\}", "", c) for c in found}
        candidates = [h for h in self.by_name.get(name, []) if h["path"] in stripped and not h.get("qualified")]
        return candidates[0] if len(candidates) == 1 and len(found) == 1 else None

    def lookup(self, name):
        """The unique local helper with this final segment, else None."""
        found = self.by_name.get(name, [])
        return found[0] if len(found) == 1 else None

    def subtree(self, path):
        seen, pending = {path}, [path]
        while pending:
            for child in self.children.get(pending.pop(), []):
                if child not in seen:
                    seen.add(child)
                    pending.append(child)
        return seen

    def touches_storage(self, path):
        return any("storage" in self.sources[p] or self.storage_formals[p] for p in self.subtree(path))

    def _site(self, path, line, end_line, method):
        """The unique token-interface LLBC call of `method` spanning these lines in `path`."""
        found = [s for s in self.sites.get(path, []) if (s["line"], s["end_line"]) == (line, end_line)
                 and _CLIENT_SITE.fullmatch(s["callee"]) and _CLIENT_SITE.fullmatch(s["callee"])[2] == method]
        if len(found) != 1:
            return None
        kind = _CLIENT_SITE.fullmatch(found[0]["callee"])[1]
        return found[0] if _token_type(kind) else None

    def mark(self, path, tokens, lines):
        """Rename token-client constructors and methods whose LLBC callee is a token interface.

        The parser accepts only marked calls, so a `vault::Client` with a
        `transfer` method never becomes a custody move. Same token count.
        """
        out = list(tokens)
        for i, token in enumerate(tokens):
            if token == "new" and tokens[i - 1:i] == ["::"] and tokens[i + 1:i + 2] == ["("] and i >= 2:
                start = i - 2
                while start >= 2 and tokens[start - 1] == "::" and re.fullmatch(r"\w+", tokens[start - 2]):
                    start -= 2
                close = _close(tokens, i + 1)
                if close is not None and self._site(path, lines[start], lines[close], "new"):
                    out[i - 2] = TOKEN_CLIENT
            elif (i and tokens[i - 1] == "." and tokens[i + 1:i + 2] == ["("]
                  and token in ("transfer", "transfer_from", "balance", "approve")):
                close = _close(tokens, i + 1)
                start = i - 2
                if start >= 0 and tokens[start] == ")":
                    depth = 0
                    while start >= 0:
                        depth += tokens[start] == ")"
                        depth -= tokens[start] == "("
                        if not depth:
                            break
                        start -= 1
                    start -= 1
                    while start >= 2 and tokens[start - 1] == "::":
                        start -= 2
                site = close is not None and start >= 0 and self._site(path, lines[start], lines[close], token)
                if site:
                    ident = len(self.marked)
                    self.marked[ident] = (path, site["line"], site["end_line"], site["callee"])
                    out[i] = f"{TOKEN_METHOD}{token}__{ident}"
        return out

    def guard_clause(self, path):
        """The helper's body starts with `if C { return E; }`: inlining splits it into two paths."""
        tokens = self.sources[path]
        if "{" not in tokens:
            return False
        body = tokens[tokens.index("{") + 1:-1]
        if body[:1] != ["if"] or "{" not in body:
            return False
        open_ = body.index("{")
        close = _close(body, open_)
        if close is None or body[open_ + 1:open_ + 2] != ["return"] or body[close + 1:close + 2] == ["else"]:
            return False
        # Only a straight-line remainder splits cleanly; otherwise the call stays opaque, as before.
        return not any(t in ("return", "while", "loop", "for", "match", "if") for t in body[close + 1:])

    def constructs(self, path):
        """The helper's whole body is one struct literal: a pure constructor or conversion."""
        tokens = self.sources[path]
        if "{" not in tokens:
            return False
        body = tokens[tokens.index("{") + 1:-1]
        return (len(body) >= 3 and re.fullmatch(r"[A-Z]\w*", body[0]) is not None and body[1] == "{"
                and _close(body, 1) == len(body) - 1)

    def self_type(self, path):
        """The impl self type of a method, from its qualified LLBC path, else None."""
        helper = next((h for hs in self.by_name.values() for h in hs if h["path"] == path), None)
        match = re.search(r"\{([\w:]+)\}::\w+$", (helper or {}).get("qualified") or "")
        return match[1].split("::")[-1] if match else None

    def receiver(self, path):
        """`self`, `&self` or `&mut self` when the helper is a method, else None."""
        tokens = self.sources[path]
        if "fn" not in tokens:
            return None
        i = tokens.index("fn") + 2
        for form in (["&", "mut", "self"], ["&", "self"], ["mut", "self"], ["self"]):
            if tokens[i + 1:i + 1 + len(form)] == form and tokens[i + 1 + len(form)] in (",", ")"):
                return " ".join(form).replace("& ", "&")
        return None

    def formal_types(self, path):
        """Each formal's declared type tokens, `self` included."""
        tokens = self.sources[path]
        i = tokens.index("fn") + 2
        types, current, depth = {}, [], 0
        for token in tokens[i + 1:]:
            if not depth and token in (",", ")"):
                if current:
                    at = 1 if current[0] == "mut" else 0
                    if "self" in current[:3] and ":" not in current:
                        types["self"] = current
                    elif len(current) > at + 1 and current[at + 1] == ":":
                        types[current[at]] = current[at + 2:]
                if token == ")":
                    break
                current = []
                continue
            depth += token in ("(", "[", "{", "<")
            depth -= token in (")", "]", "}", ">")
            current.append(token)
        return types

    def member_writes(self, path, formal, seen=frozenset()):
        """Members of the struct behind `formal` that the helper may assign, or None if unknown.

        Follows `formal.m = …`, `&mut self` methods on it, and `&mut` forwarding
        to other closure helpers. Any other mutable use is unknown.
        """
        if (path, formal) in seen:
            return set()
        seen = seen | {(path, formal)}
        tokens = self.sources[path]
        body = tokens[tokens.index("{"):]
        writes = set()
        for i, t in enumerate(body):
            if t != formal or body[i - 1:i] in (["."], ["::"]):
                continue
            nxt = body[i + 1:i + 5]
            if nxt[:1] == ["."] and len(nxt) > 2 and nxt[2] == "=":
                writes.add(nxt[1])
            elif nxt[:1] == ["."] and len(nxt) > 2 and nxt[2] == "(":
                helper = self.lookup(nxt[1])
                kind = helper and self.receiver(helper["path"])
                if kind == "&mut self":
                    inner = self.member_writes(helper["path"], "self", seen)
                    if inner is None:
                        return None
                    writes |= inner
                elif kind is None and helper is None and nxt[1] not in ("clone",):
                    # A method outside the closure on a mutable struct: unknown.
                    return None
            elif nxt[:1] in ([","], [")"]) and body[i - 1:i] in (["("], [","], ["mut"]):
                # Passed on: find the callee and the parameter position.
                j, depth = i, 0
                while j > 0:
                    j -= 1
                    depth += body[j] == ")"
                    depth -= body[j] == "("
                    if depth < 0:
                        break
                callee = body[j - 1] if j > 0 else None
                helper = callee and self.lookup(callee)
                if helper is None:
                    return None
                args, _ = _split_args(body, j)
                position = next(k for k, a in enumerate(args) if formal in a)
                formals = list(self.formal_types(helper["path"]))
                offset = 1 if formals[:1] == ["self"] else 0
                if position + offset >= len(formals):
                    return None
                inner = self.member_writes(helper["path"], formals[position + offset], seen)
                if inner is None:
                    return None
                writes |= inner
        return writes

    def reads_self(self, path):
        """An impl method whose receiver is `&self`: it cannot mutate the struct it is called on."""
        tokens = self.sources[path]
        if "fn" not in tokens:
            return False
        i = tokens.index("fn")
        return tokens[i + 2:i + 6] == ["(", "&", "self", ")"] or tokens[i + 2:i + 6] == ["(", "&", "self", ","]

    def external_function(self, name):
        """Charon resolved a non-local callee with this final segment (a library function)."""
        return any(e.endswith("::" + name) and not e.startswith(("soroban_sdk::storage", "soroban_sdk::env::storage"))
                   for e in self.external)

    def calls_tokens(self, path):
        """The helper's reachable bodies call a token interface (per LLBC call site)."""
        return any(self._site(p, s["line"], s["end_line"], _CLIENT_SITE.fullmatch(s["callee"])[2])
                   for p in self.subtree(path) for s in self.sites.get(p, [])
                   if _CLIENT_SITE.fullmatch(s["callee"]))

    def tag(self, path):
        """reads / external / pure tags for a call kept opaque; storage writes raise Unsupported."""
        if path in self.tags:
            return self.tags[path]
        tags = set()
        for member in sorted(self.subtree(path)):
            tokens = self.sources[member]
            handles = self.storage_formals[member]
            for i, token in enumerate(tokens):
                if token == "storage":
                    # Only `.storage().<durability>().get|has|extend_ttl` reads.
                    if not (tokens[i - 1:i] == ["."] and tokens[i + 1:i + 4] == ["(", ")", "."]
                            and tokens[i + 5:i + 8] == ["(", ")", "."]
                            and tokens[i + 8:i + 9] in (["get"], ["has"], ["extend_ttl"])):
                        raise _Unsupported(f"opaque call to {path} reaches a storage write in {member}")
                    tags.add("reads")
                elif token in handles and tokens[i + 1:i + 2] == ["."]:
                    method = tokens[i + 2:i + 3]
                    if method not in (["get"], ["has"], ["extend_ttl"]):
                        raise _Unsupported(f"opaque call to {path} may write through storage handle "
                                           f"{token} in {member}")
                    tags.add("reads")
                elif token in ("invoke_contract", "try_invoke_contract") or (
                        token == "new" and tokens[i - 1:i] == ["::"] and i >= 2
                        and (tokens[i - 2].endswith("Client") or tokens[i - 2] == TOKEN_CLIENT)):
                    tags.add("external")
        self.tags[path] = tags
        return tags


def _split_args(tokens, open_index):
    """Top-level argument token lists of the group opening at open_index, and its close."""
    args, current, depth = [], [], 0
    for i in range(open_index + 1, len(tokens)):
        token = tokens[i]
        if not depth and token in (",", ")"):
            if current:
                args.append(current)
            if token == ")":
                return args, i
            current = []
            continue
        depth += token in ("(", "[", "{")
        depth -= token in (")", "]", "}")
        current.append(token)
    raise _Unsupported


def _actual(arg):
    """An identifier or member-path argument (token list), optionally borrowed, `&mut` or cloned.

    Returns a name, or a token list for a member path such as `self.env`.
    """
    tokens = list(arg)
    if tokens[:2] == ["&", "mut"]:
        tokens = tokens[2:]
    elif tokens[:1] == ["&"]:
        tokens = tokens[1:]
    if tokens[-4:] == [".", "clone", "(", ")"]:
        tokens = tokens[:-4]
    _check(tokens and len(tokens) % 2 == 1 and all(
        (t == "." if i % 2 else re.fullmatch(r"[a-zA-Z_]\w*", t)) for i, t in enumerate(tokens)))
    _check(tokens[0] not in _KEYWORDS - {"self"})
    return tokens[0] if len(tokens) == 1 else tokens


def _call(tokens):
    """(callee segment, argument token lists, end, receiver) of `path::f(..)` or `recv.f(..)`, or None."""
    if (len(tokens) >= 4 and re.fullmatch(r"[a-zA-Z_]\w*", tokens[0]) and tokens[1] == "."
            and re.fullmatch(r"[a-z_]\w*", tokens[2]) and tokens[3] == "("):
        args, end = _split_args(tokens, 3)
        return tokens[2], args, end, tokens[0]
    i = 0
    while i + 1 < len(tokens) and tokens[i + 1] == "::":
        i += 2
    if i + 1 >= len(tokens) or tokens[i + 1] != "(" or not re.fullmatch(r"[a-z_]\w*", tokens[i]):
        return None
    if any(not re.fullmatch(r"\w+", tokens[j]) for j in range(0, i, 2)):
        return None
    args, end = _split_args(tokens, i + 1)
    return tokens[i], args, end, None, tokens[i - 2] if i >= 2 else None


def expand(source, name, closure, depth=8, tokens=False, guarded=False, runner=None, paths_mode=False):
    """Splice storage-touching local helpers into one flat body with unique let names.

    Returns the rewritten source and the ordered list of inlined helper
    citations. Raises _Unsupported if the method or a spliced helper leaves
    the straight-line subset.
    """
    from .infer import method_parser

    helpers = Helpers(closure, guarded, runner)
    inline_tokens = tokens
    cursor = method_parser(source, name)
    tokens = cursor.tokens
    every = list(_tokens(source))
    lines = _lines(source, closure["root"].get("line") or 0)[len(every) - len(tokens):]
    tokens = helpers.mark(closure["root"]["path"], tokens, lines)
    open_index = tokens.index("{")
    close = _block(tokens, open_index)
    head = ["pub", "fn", name] + tokens[:open_index]
    formals, _ = _formals(tokens, 0)
    chain = []

    def inlinable(value, owner):
        """Inline a call that reaches storage or token calls, or that may mutate a caller's struct."""
        call = _call(value)
        helper = call and helpers.resolve(call[0], call[4] if len(call) > 4 else None, owner,
                                          method=call[3] is not None)
        if not helper:
            return None, None
        receiver = helpers.receiver(helper["path"])
        if (call[3] is None) != (receiver is None):
            return None, None
        mutates = receiver == "&mut self" or any(a[:2] == ["&", "mut"] for a in call[1])
        if (mutates or helpers.touches_storage(helper["path"]) or helpers.constructs(helper["path"])
                or paths_mode and helpers.guard_clause(helper["path"]) or
                inline_tokens and helpers.calls_tokens(helper["path"])):
            return call, helper
        return None, None

    def parts(body, visible, owner):
        """Statements with their tail flag. `helper(..).member` becomes a fresh let and its member."""
        statements, tail = _statements(body)
        for statement in statements + ([tail] if tail else []):
            is_tail = statement is tail
            bind, value = [], statement
            if statement[:1] == ["*"] and len(statement) > 3 and statement[2] == "=" and statement[1] in visible:
                # `*r = e;` through an inlined `&mut` formal, renamed to the caller's local.
                statement = statement[1:]
            if (len(statement) > 2 and statement[1] == "=" and statement[0] in visible
                    and re.fullmatch(r"[a-zA-Z_]\w*", statement[0])):
                # `x = e;` rebinds a local: straight-line code reads it as a new let.
                statement = ["let"] + statement
            if statement[:1] == ["let"]:
                _check("=" in statement)
                eq = statement.index("=")
                bind, value = statement[:eq + 1], statement[eq + 1:]
            call, _ = inlinable(value, owner)
            if bind[1:2] == ["("] and not call:
                # A tuple from a call kept opaque: bind it once, then each element.
                fresh = _fresh("tuple", visible | set(body))
                visible.add(fresh)
                yield ["let", fresh, "="] + value, False
                names = [t for t in bind[2:bind.index(")")] if t not in (",", "mut")]
                for k, n in enumerate(names):
                    visible.add(n)
                    yield ["let", n, "=", fresh, ".", str(k)], False
                continue
            if call and call[2] < len(value) - 2 and value[call[2] + 1] == ".":
                # `helper(..).member` or `helper(..).method(..)`: bind the result first.
                fresh = _fresh(call[0] + "_result", visible | set(body))
                visible.add(fresh)
                yield ["let", fresh, "="] + value[:call[2] + 1], False
                yield bind + [fresh] + value[call[2] + 1:], is_tail
            else:
                yield statement, is_tail

    def havoc(path, call, value, is_tail):
        """A non-inlinable call that mutates caller structs: keep it opaque and havoc exactly the
        members its cited sources may assign. Its subtree must write no storage."""
        helpers.tag(path)
        formals_ = list(helpers.formal_types(path))
        out_tokens = ["__srbl_mutating_call", "!", "("] + [t for t in value if t != "mut"] + [")", ";"]
        for k, arg in enumerate(call[1]):
            if arg[:2] != ["&", "mut"]:
                continue
            target = _actual(arg)
            _check(isinstance(target, str) and k < len(formals_))
            members = helpers.member_writes(path, formals_[k])
            if members is None:
                raise _Unsupported(f"{path}: mutates {target} beyond its cited member writes")
            for m in sorted(members):
                out_tokens += [target, ".", m, "=", "__srbl_havoc", ";"]
        _check(not is_tail)
        return out_tokens

    def frame_branch(statement):
        """An `if C { A } [else { B }]` statement, kept whole as a checked opaque marker."""
        return ["__srbl_frame_branch", "!", "("] + statement + [")", ";"]

    def guard_return(h_body):
        """`if C { return E; } rest`: (C, E, rest) for a leading guard-clause early return, else None."""
        if h_body[:1] != ["if"] or "{" not in h_body:
            return None
        open_ = h_body.index("{")
        close_ = _close(h_body, open_)
        if close_ is None or h_body[close_ + 1:close_ + 2] == ["else"]:
            return None
        arm = h_body[open_ + 1:close_]
        if arm[:1] != ["return"] or "return" in arm[1:]:
            return None
        value = arm[1:-1] if arm[-1:] == [";"] else arm[1:]
        return h_body[1:open_], value, h_body[close_ + 1:]

    def combine(alternatives, options):
        out = [(a + o, ca + co) for a, ca in alternatives for o, co in options]
        if len(out) > 16:
            raise _Unsupported("more than 16 paths")
        return out

    def splice(body, visible, level, owner):
        """Alternatives (tokens, path conditions) for a body. One alternative per path."""
        alternatives = [([], [])]
        for statement, is_tail in parts(body, visible, owner):
            if statement[:1] == ["if"]:
                alternatives = combine(alternatives, [(frame_branch(statement), [])])
                continue
            bind, value = None, statement
            if statement[:1] == ["let"]:
                eq = statement.index("=") if "=" in statement else None
                _check(eq is not None)
                bind, value = statement[:eq + 1], statement[eq + 1:]
            call, helper = inlinable(value, owner)
            if not (helper and call[2] == len(value) - 1):
                alternatives = combine(alternatives, [(statement + ([] if is_tail else [";"]), [])])
                visible.update(_declared_all(statement))
                continue
            path = helper["path"]
            if level >= depth:
                raise _Unsupported(f"storage helpers nest deeper than {depth} at {path}")
            require(sha256(helper["source"].encode()).hexdigest() == helper["sha256"], "changed storage helper")
            hoisted = []
            try:
                h_tokens = list(_tokens(helper["source"]))
                h_tokens = helpers.mark(path, h_tokens, _lines(helper["source"], helper.get("line") or 0))
                h_formals, h_head, h_body = _signature(_shorthand(h_tokens))
                actuals = [call[3]] if call[3] else []
                for arg in call[1]:
                    try:
                        actuals.append(_actual(arg))
                    except _Unsupported:
                        # An expression argument: evaluate it first, in argument order, into a fresh local.
                        _check(arg[:2] != ["&", "mut"] and "mut" not in arg)
                        fresh = _fresh("arg", visible | set(arg))
                        visible.add(fresh)
                        hoisted += ["let", fresh, "="] + arg + [";"]
                        actuals.append(fresh)
            except _Unsupported:
                raise _Unsupported(f"{path}: signature or argument outside identifier forwarding") from None
            _check(len(actuals) == len(h_formals))
            guard = guard_return(h_body)
            rest_body = guard[2] if guard else h_body
            if ("return" in rest_body or any(t in ("while", "loop", "for", "match") for t in rest_body)):
                if call[3] is None and any(a[:2] == ["&", "mut"] for a in call[1]):
                    alternatives = combine(alternatives, [(havoc(path, call, value, is_tail), [])])
                    continue
                raise _Unsupported(f"{path}: early return or control flow beyond a leading guard clause")
            h_statements, h_tail = _statements(rest_body)
            types = helpers.formal_types(path)
            # Every Env value is the one host environment: bind Env formals to the method's env.
            actuals = [formals[0] if types.get(f, [])[-1:] == ["Env"] else a for f, a in zip(h_formals, actuals)]
            mapping = dict(zip(h_formals, actuals))
            taken = visible | set(h_body) | {a if isinstance(a, str) else a[0] for a in actuals}
            for st in h_statements:
                for local in _declared_all(st):
                    if local not in mapping:
                        mapping[local] = _fresh(local, taken) if local in visible else local
            self_type = helpers.self_type(path)

            def prepare(tokens_):
                renamed_ = _rename(tokens_, mapping)
                if self_type:
                    # `Self { … }` names the impl's type, so literals of different impls stay apart.
                    renamed_ = [self_type if t == "Self" and renamed_[k + 1:k + 2] in (["{"], ["::"]) else t
                                for k, t in enumerate(renamed_)]
                return renamed_

            chain.append(dict(path=helper["path"], citation=helper["citation"], sha256=helper["sha256"],
                              arguments={f: a if isinstance(a, str) else "".join(a)
                                         for f, a in zip(h_formals, actuals)}))
            if guard:
                # Two complementary paths: the guard holds and returns early, or it fails and the rest runs.
                condition = _join_tokens(prepare(guard[0]))
                inners = [(prepare(guard[1]), [dict(condition=condition, holds=True, at=path)]),
                          (prepare(rest_body), [dict(condition=condition, holds=False, at=path)])]
            else:
                inners = [(prepare(h_body), [])]
            options = []
            for inner_body, conds in inners:
                for inner, inner_conds in splice(inner_body, visible, level + 1, path):
                    options.append((hoisted + bound(inner, bind, is_tail, h_head, visible), conds + inner_conds))
            alternatives = combine(alternatives, options)
        return alternatives

    def bound(inner, bind, is_tail, h_head, visible):
        """Attach an inlined body's tail to its binding (or keep it as a statement)."""
        inner = list(inner)
        if bind is None and not is_tail:
            # A discarded result: keep its tail as a statement.
            if inner and inner[-1] != ";":
                inner.append(";")
        elif bind is not None and bind[1:2] == ["("]:
            # `let (a, mut b) = helper(..)` with a tuple tail: one let per element.
            _check(inner and inner[-1] != ";")
            cut = _tail_start(inner)
            tail = inner[cut:]
            _check(tail[:1] == ["("] and _close(tail, 0) == len(tail) - 1)
            elements, _ = _split_args(tail, 0)
            pattern = [t for t in bind[2:bind.index(")")] if t != ","]
            names = []
            for j, t in enumerate(pattern):
                if t != "mut":
                    names.append((pattern[j - 1] == "mut" if j else False, t))
            _check(len(names) == len(elements))
            lets = []
            for (mutable, n), element in zip(names, elements):
                lets += ["let"] + (["mut"] if mutable else []) + [n, "="] + element + [";"]
                visible.add(n)
            inner = inner[:cut] + lets
        elif bind is not None:
            _check(inner and inner[-1] != ";")
            cut = _tail_start(inner)
            returns = h_head[h_head.index("->") + 1:] if "->" in h_head else []
            if ":" not in bind and returns and _untyped_read(inner[cut:]):
                # An untyped `.get(&k)` takes its type from the helper's declared result.
                bind = bind[:-1] + [":"] + returns + ["="]
            inner = inner[:cut] + bind + inner[cut:] + [";"]
            visible.add(_declared(bind))
        return inner

    body_tokens = tokens[open_index + 1:close]
    if _returns_result(head):
        body_tokens = result_success_path(body_tokens)
    paths = []
    for flat, conditions in splice(body_tokens, set(formals), 0, closure["root"]["path"]):
        statements, tail = _statements(flat)
        statements, tail = _unshadow(formals, statements, tail)
        body = [t for s_ in statements for t in s_ + [";"]] + tail
        paths.append((" ".join(head + ["{"] + body + ["}"]), conditions))
    if paths_mode:
        return paths, chain, helpers
    if len(paths) != 1:
        raise _Unsupported(f"{len(paths)} paths; path-sensitive analysis is required")
    return paths[0][0], chain, helpers


def _untyped_read(tokens):
    """A storage `.get(` without a turbofish in this expression."""
    return any(t == "get" and tokens[i - 1:i] == ["."] and tokens[i + 1:i + 2] == ["("] and "storage" in tokens
               for i, t in enumerate(tokens))


def _join_tokens(tokens):
    out = ""
    for token in tokens:
        if out and re.match(r"\w", token) and re.search(r"\w$", out):
            out += " "
        out += token
    return out


def _tail_start(tokens):
    """Index where the trailing expression of a flat token body starts."""
    depth, last = 0, 0
    for i, token in enumerate(tokens):
        if token in ("(", "[", "{"):
            depth += 1
        elif token in (")", "]", "}"):
            depth -= 1
        elif token == ";" and not depth:
            last = i + 1
    return last


def extended(source, name, closure, tokens=False, guarded=False, runner=None):
    """Expand storage helpers and inventory the flat body with the extended statement set.

    Returns (analysis, inlined chain), (None, reason) when the method body
    cannot be expanded, or (None, None) without a complete closure.
    """
    usable, events, others = closure_gaps(closure, guarded, runner)
    if not usable:
        if closure.get("status") == "partial":
            return None, "helper closure is partial: " + "; ".join(others)
        return None, None
    try:
        text, chain, helpers = expand(source, name, closure, tokens=tokens, guarded=guarded, runner=runner)
    except (_Unsupported, ValueError) as error:
        return None, f"helper expansion failed: {str(error) or type(error).__name__}"
    return storage_effects.extract(text, [name], address_keys=True, helpers=helpers), chain


_BATCH_CALL = re.compile(r"(?:\w+::)*run_batch")


def batch_leg(source, name, closure):
    """The per-entry leg of `run_batch(&env, entries, true, leg)`, or None.

    Returns (leg source, leg arguments, citation). The leg source is a
    synthetic method `name(env, captured…, entry: Entry)` that calls the leg
    once with the entry as a contracttype argument. The leg is analyzed in
    place of the batch only because run_batch asserts that markets are unique
    (`unique_markets = true`), so no two legs of one call touch one market;
    the citation points at that assertion.
    """
    from .infer import method_parser

    try:
        tokens = method_parser(source, name).tokens
        formals, close = _formals(tokens, 0)
        types = {}
        args, _ = _args(tokens, 0)
        for arg in args:
            formal, _, ty = arg.partition(":")
            types[formal.removeprefix("mut")] = ty
        body_open = tokens.index("{", close)
        end = _block(tokens, body_open)
        body = tokens[body_open + 1:end]
        call = _call(body)
        _check(call and _BATCH_CALL.fullmatch("".join(body[:body.index("(")])) and call[2] == len(body) - 1)
        env = formals[0]
        pieces, _ = _args(body, body.index("("))
        batch_args = []
        for piece in pieces:
            # `|env, entry| …` splits at its parameter comma: rejoin until both pipes are seen.
            if batch_args and batch_args[-1].startswith("|") and batch_args[-1].count("|") < 2:
                batch_args[-1] += "," + piece
            else:
                batch_args.append(piece)
        _check(len(batch_args) == 4 and batch_args[0] == "&" + env and batch_args[2] == "true")
        entries = batch_args[1]
        element = re.fullmatch(r"Vec<(\w+)>", types.get(entries, ""))
        _check(element)
        leg = batch_args[3]
        closure_leg = re.fullmatch(r"\|(\w+),(\w+)\|\{?((?:\w+::)*\w+)\((.*)\)\}?", leg)
        if closure_leg:
            inner_env, inner_entry, path, inner = closure_leg.groups()
            leg_args = [a for a in _args(list(_tokens(f"f({inner})")), 1)[0]]
            renamed = []
            for a in leg_args:
                renamed.append({inner_env: "&" + env, inner_entry: "&entry"}.get(a, a))
            captured = [formal for formal in formals[1:] if formal != entries]
        else:
            _check(re.fullmatch(r"(?:\w+::)*\w+", leg))
            path, renamed, captured = leg, ["&" + env, "&entry"], [f for f in formals[1:] if f != entries]
        runner = next((h for h in closure.get("helpers", []) if _BATCH_CALL.fullmatch(h["path"].split("::")[-1])), None)
        _check(runner is not None)
        helper = Helpers(closure, True, runner["path"]).lookup(path.split("::")[-1])
        _check(helper is not None)
        lines = runner["source"].split("\n")
        assertion = next((i for i, line in enumerate(lines) if "assert_with_error!" in line and "repeated" in line), None)
        _check(assertion is not None)
        params = ", ".join([f"{env}: Env"] + [f"{c}: {types[c]}" for c in captured] + [f"entry: {element[1]}"])
        leg_source = f"pub fn {name}({params}) {{ {path}({', '.join(renamed)}); }}"
        citation = f"{runner['file']}#L{runner['line'] + assertion}"
        return leg_source, dict(leg=helper["path"], runner=runner["path"], unique_markets=citation)
    except (_Unsupported, ValueError):
        return None


def extended_paths(source, name, closure, tokens=False, guarded=False, runner=None):
    """Like extended, but one analysis per path: [(analysis, conditions)], inlined chain.

    Paths split only at a leading guard-clause early return in an inlined
    helper, into the guard holding and failing, so they are exhaustive.
    Returns (None, reason) when the body cannot be expanded.
    """
    usable, _, others = closure_gaps(closure, guarded, runner)
    if not usable:
        return None, ("helper closure is partial: " + "; ".join(others)) if others else None
    try:
        paths, chain, helpers = expand(source, name, closure, tokens=tokens, guarded=guarded, runner=runner,
                                       paths_mode=True)
    except (_Unsupported, ValueError) as error:
        return None, f"helper expansion failed: {str(error) or type(error).__name__}"
    return [(storage_effects.extract(text, [name], address_keys=True, helpers=helpers), conditions)
            for text, conditions in paths], chain
