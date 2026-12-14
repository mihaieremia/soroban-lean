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


def _statements(tokens):
    """Split a block body at top-level semicolons; the last part is the tail."""
    parts, current, depth = [], [], 0
    for token in tokens:
        if token in ("(", "[", "{"):
            depth += 1
        elif token in (")", "]", "}"):
            depth -= 1
            _check(depth >= 0)
        if token == ";" and not depth:
            parts.append(current)
            current = []
        else:
            current.append(token)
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
            if current:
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
    return [mapping.get(t, t) if _renamable(tokens, i) else t for i, t in enumerate(tokens)]


def _declared(statement):
    """The name a top-level let introduces, or None."""
    if statement[:1] != ["let"]:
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


def closure_gaps(closure, guarded=False):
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
        return _EVENT_DECLARATION.fullmatch(gap) or guarded and root and gap.startswith(own)

    events = [g for g in gaps if accounted(g)]
    others = [g for g in gaps if not accounted(g)]
    usable = closure.get("status") == "complete" or (closure.get("status") == "partial" and bool(events)
                                                     and not others)
    return usable, events, others


class Helpers:
    """Content-pinned local helpers of one usable closure, indexed by final path segment."""

    def __init__(self, closure, guarded=False):
        _check(closure_gaps(closure, guarded)[0])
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


def _actual(arg):
    """An identifier argument, optionally borrowed or cloned."""
    match = re.fullmatch(r"&?([a-zA-Z_]\w*)(?:\.clone\(\))?", arg)
    _check(match and match[1] not in _KEYWORDS)
    return match[1]


def _call(tokens):
    """(callee segment, args, end) of `path::to::f(args)`, or None."""
    i = 0
    while i + 1 < len(tokens) and tokens[i + 1] == "::":
        i += 2
    if i + 1 >= len(tokens) or tokens[i + 1] != "(" or not re.fullmatch(r"[a-z_]\w*", tokens[i]):
        return None
    if any(not re.fullmatch(r"\w+", tokens[j]) for j in range(0, i, 2)):
        return None
    args, end = _args(tokens, i + 1)
    return tokens[i], args, end


def expand(source, name, closure, depth=8, tokens=False, guarded=False):
    """Splice storage-touching local helpers into one flat body with unique let names.

    Returns the rewritten source and the ordered list of inlined helper
    citations. Raises _Unsupported if the method or a spliced helper leaves
    the straight-line subset.
    """
    from .infer import method_parser

    helpers = Helpers(closure, guarded)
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

    def inlinable(value):
        call = _call(value)
        helper = call and helpers.lookup(call[0])
        if helper and (helpers.touches_storage(helper["path"]) or
                       inline_tokens and helpers.calls_tokens(helper["path"])):
            return call, helper
        return None, None

    def parts(body, visible):
        """Statements with their tail flag. `helper(..).member` becomes a fresh let and its member."""
        statements, tail = _statements(body)
        for statement in statements + ([tail] if tail else []):
            is_tail = statement is tail
            bind, value = [], statement
            if statement[:1] == ["let"]:
                _check("=" in statement)
                eq = statement.index("=")
                bind, value = statement[:eq + 1], statement[eq + 1:]
            call, _ = inlinable(value)
            if call and call[2] < len(value) - 2 and value[call[2] + 1] == ".":
                # `helper(..).member` or `helper(..).method(..)`: bind the result first.
                fresh = _fresh(call[0] + "_result", visible | set(body))
                visible.add(fresh)
                yield ["let", fresh, "="] + value[:call[2] + 1], False
                yield bind + [fresh] + value[call[2] + 1:], is_tail
            else:
                yield statement, is_tail

    def splice(body, visible, level):
        out = []
        for statement, is_tail in list(parts(body, visible)):
            bind, value = None, statement
            if statement[:1] == ["let"]:
                eq = statement.index("=") if "=" in statement else None
                _check(eq is not None)
                bind, value = statement[:eq + 1], statement[eq + 1:]
            call, helper = inlinable(value)
            if not (helper and call[2] == len(value) - 1):
                out.append(statement + ([] if is_tail else [";"]))
                name_ = _declared(statement)
                if name_:
                    visible.add(name_)
                continue
            path = helper["path"]
            if level >= depth:
                raise _Unsupported(f"storage helpers nest deeper than {depth} at {path}")
            require(sha256(helper["source"].encode()).hexdigest() == helper["sha256"], "changed storage helper")
            try:
                h_tokens = list(_tokens(helper["source"]))
                h_tokens = helpers.mark(path, h_tokens, _lines(helper["source"], helper.get("line") or 0))
                h_formals, h_head, h_body = _signature(h_tokens)
                actuals = [_actual(a) for a in call[1]]
            except _Unsupported:
                raise _Unsupported(f"{path}: signature or argument outside identifier forwarding") from None
            _check(len(actuals) == len(h_formals))
            if "return" in h_body:
                raise _Unsupported(f"{path}: early return")
            h_statements, h_tail = _statements(h_body)
            mapping = dict(zip(h_formals, actuals))
            for st in h_statements:
                local = _declared(st)
                if local and local not in mapping:
                    mapping[local] = _fresh(local, visible | set(h_body) | set(actuals)) if local in visible else local
            renamed = _rename(h_body, mapping)
            chain.append(dict(path=helper["path"], citation=helper["citation"], sha256=helper["sha256"],
                              arguments=dict(zip(h_formals, actuals))))
            inner = splice(renamed, visible, level + 1)
            if bind is None and not is_tail:
                # A discarded result: keep its tail as a statement.
                if inner and inner[-1] != ";":
                    inner.append(";")
            elif bind is not None:
                _check(inner and inner[-1] != ";")
                cut = _tail_start(inner)
                returns = h_head[h_head.index("->") + 1:] if "->" in h_head else []
                if ":" not in bind and returns and _untyped_read(inner[cut:]):
                    # An untyped `.get(&k)` takes its type from the helper's declared result.
                    bind = bind[:-1] + [":"] + returns + ["="]
                inner = inner[:cut] + bind + inner[cut:] + [";"]
                visible.add(_declared(bind))
            out.append(inner)
        return [t for part in out for t in part]

    flat = splice(tokens[open_index + 1:close], set(formals), 0)
    statements, tail = _statements(flat)
    statements, tail = _unshadow(formals, statements, tail)
    body = [t for s in statements for t in s + [";"]] + tail
    return " ".join(head + ["{"] + body + ["}"]), chain, helpers


def _untyped_read(tokens):
    """A storage `.get(` without a turbofish in this expression."""
    return any(t == "get" and tokens[i - 1:i] == ["."] and tokens[i + 1:i + 2] == ["("] and "storage" in tokens
               for i, t in enumerate(tokens))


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


def extended(source, name, closure, tokens=False, guarded=False):
    """Expand storage helpers and inventory the flat body with the extended statement set.

    Returns (analysis, inlined chain), (None, reason) when the method body
    cannot be expanded, or (None, None) without a complete closure.
    """
    usable, events, others = closure_gaps(closure, guarded)
    if not usable:
        if closure.get("status") == "partial":
            return None, "helper closure is partial: " + "; ".join(others)
        return None, None
    try:
        text, chain, helpers = expand(source, name, closure, tokens=tokens, guarded=guarded)
    except (_Unsupported, ValueError) as error:
        return None, f"helper expansion failed: {str(error) or type(error).__name__}"
    return storage_effects.extract(text, [name], address_keys=True, helpers=helpers), chain
