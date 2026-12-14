"""Propose scalar rules from a small Rust expression grammar, without running Rust.

The result describes the implementation, not business intent. Neither parsing nor
matching a pattern grants proof credit. The caller must independently bind the ABI
and check the generated obligation against the extracted method.
"""
from dataclasses import dataclass
import re

from . import formula
from .execution import CheckError


class _Unsupported(Exception):
    pass


def _check(condition):
    if not condition:
        raise _Unsupported


_TOKEN = re.compile(
    r'\s+|//[^\n]*|/\*|(?:b|c)?r#*"|(?:b|c)?"(?:[^"\\]|\\.)*"|'
    r"'(?:[^'\\]|\\.)'|r#\w+|\w+|->|::|<=|>=|==|!=|.", re.S)
_COMMENT = re.compile(r'/\*|\*/')
_IDENT = re.compile(r'[A-Za-z_][A-Za-z_0-9]*')
_CLOSE = {"(": ")", "[": "]", "{": "}"}


def _tokens(source):
    """Keep comment and literal contents out of method discovery."""
    for token, _, _ in _spans(source):
        yield token


def _spans(source):
    """Normalized Rust tokens with half-open character offsets."""
    i = 0
    declaration = False
    while i < len(source):
        start = i
        token = _TOKEN.match(source, i)[0]
        i += len(token)
        if token.isspace() or token.startswith("//"):
            continue
        if token == "/*":
            depth = 1
            while depth:
                mark = _COMMENT.search(source, i)
                _check(mark)
                depth += 1 if mark[0] == "/*" else -1
                i = mark.end()
            continue
        _check(token != '"')
        # Charon omits the raw marker from item names. Keep offsets on
        # the original spelling, and never turn a raw name into syntax.
        raw_name = declaration and token.startswith("r#") and _IDENT.fullmatch(token[2:])
        declaration = token in ("fn", "mod")
        if raw_name and token[2:] not in ("_", "self", "super", "crate", "Self"):
            token = token[2:]
        if token.endswith('"') and token.count('"') == 1:  # raw string opener
            end = '"' + '#' * token.count('#')
            close = source.find(end, i)
            _check(close >= 0)
            i = close + len(end)
            yield "<literal>", start, i
        elif token.endswith(('"', "'")):
            yield "<literal>", start, i
        else:
            yield token, start, i


def method_parser(source: str, endpoint: str):
    """Return a cursor at the opening parenthesis of one public method.

    All rule proposers share method discovery. Decline ambiguous names,
    nested macro bodies and unsupported scopes.
    """
    tokens = list(_tokens(source))
    start = None
    scopes = []
    for i, token in enumerate(tokens):
        if token == "fn" and tokens[i+1:i+2] == [endpoint]:
            _check(start is None and i > 0 and tokens[i - 1] == "pub" and all(ok for _, ok in scopes))
            start = i + 2
        if token in _CLOSE:
            allowed = token == "{" and i >= 2 and tokens[i - 2] in ("impl", "mod")
            scopes.append((_CLOSE[token], allowed))
        elif token in _CLOSE.values():
            _check(scopes and scopes.pop()[0] == token)
    _check(start is not None and not scopes)
    return _Parser(tokens[start:])


@dataclass(frozen=True)
class _Expr:
    term: str
    # Names evaluated on every path. Preserve eager let bounds when inlining.
    uses: frozenset = frozenset()


def _call(op, a, b):
    if op in ("min", "max") and (a.term, b.term) == ("y", "x"):
        a, b = b, a
    text = f"{op}({a.term},{b.term})"
    _check(len(text) <= 256)
    return _Expr(text, a.uses | b.uses)


_BINARY = {"+": ("add", 1), "-": ("sub", 1), "*": ("mul", 2)}
_COMPARE = {"<": "iflt", ">": "iflt", "<=": "ifle", ">=": "ifle", "==": "ifeq", "!=": "ifeq"}


class _Parser:
    # Rule proposers read short methods. Helper-expanded storage inventories
    # raise this per cursor, never for the shared proposers.
    limit = 512

    def __init__(self, tokens):
        self.tokens = tokens
        self.i = 0

    def peek(self):
        _check(self.i < min(len(self.tokens), self.limit))
        return self.tokens[self.i]

    def take(self):
        token = self.peek()
        self.i += 1
        return token

    def accept(self, expected):
        if self.peek() == expected:
            self.take()
            return True
        return False

    def expect(self, *expected):
        for token in expected:
            _check(self.take() == token)

    def name(self):
        name = self.take()
        _check(_IDENT.fullmatch(name) and name != "_")
        return name

    def number(self, kind):
        digits = self.take().removesuffix(kind)
        _check(re.fullmatch(r"[0-9][0-9_]*", digits))
        text = digits.replace("_", "")
        _check(len(text) <= 10)
        value = int(text)
        _check(value < 2**32)
        return value

    def method(self):
        self.expect("(")
        env = self.take()
        _check(_IDENT.fullmatch(env))
        self.expect(":")
        if self.accept("soroban_sdk"):
            self.expect("::")
        self.expect("Env", ",")
        x = self.name()
        self.expect(":", "u32", ",")
        y = self.name()
        _check(len({env, x, y}) == 3)
        self.expect(":", "u32")
        self.accept(",")
        self.expect(")", "->")
        if self.accept("("):
            _check((x, y) == ("amount", "rate"))
            return self.fee()
        self.expect("u32")
        text = self.block({x: _Expr("x"), y: _Expr("y")}, tail=True).term
        for op in formula.OPS:
            if text == f"{op}(x,y)":
                return {"operation": op}
        # Reuse the scalar language's limits and mandatory domain witness.
        formula.operation("expr", text, None)
        return {"operation": "expr", "formula": text}

    def fee(self):
        self.expect("u32", ",", "u32", ")", "{")
        limit = None
        if self.accept("if"):
            self.expect("rate", ">")
            limit = self.number("u32")
            self.expect("{", "return", "(", "0", ",", "amount", ")", ";", "}")
        self.expect("let")
        product = self.name()
        self.expect("=", "(", "amount", "as", "u64", ")", "*", "(", "rate", "as", "u64", ")", ";", "let")
        charge = self.name()
        _check(len({"amount", "rate", product, charge}) == 4)
        self.expect("=", "(")
        offset = None
        if self.accept("("):
            self.expect(product, "+")
            offset = self.number("u64")
            self.expect(")")
        else:
            self.expect(product)
        self.expect("/")
        scale = self.number("u64")
        _check(scale >= 2 and limit in (None, scale) and offset in (None, scale - 1))
        self.expect(")", "as", "u32", ";", "(", "amount", "-", charge, ",", charge, ")", "}")
        return {"operation": "fee-floor" if offset is None else "fee-ceiling", "denominator": scale}

    def block(self, outer, tail=False):
        self.expect("{")
        env = outer.copy()
        while self.accept("let"):
            name = self.name()
            _check(name not in env)
            if self.accept(":"):
                self.expect("u32")
            self.expect("=")
            value = self.expr(env)
            self.expect(";")
            env[name] = _Expr(value.term, value.uses | {name})
        explicit = tail and self.accept("return")
        result = self.expr(env)
        if explicit:
            self.expect(";")
        self.expect("}")
        local = env.keys() - outer.keys()
        _check(local <= result.uses)
        return _Expr(result.term, result.uses - local)

    def expr(self, env, precedence=0):
        if self.accept("("):
            value = self.expr(env)
            self.expect(")")
        elif self.accept("if"):
            value = self.conditional(env)
        elif self.peek()[0].isdigit():
            value = _Expr(str(self.number("u32")))
        elif self.peek() in env:
            value = env[self.take()]
        else:
            namespace = self.take()
            if namespace in ("core", "std"):
                self.expect("::", "cmp")
            else:
                _check(namespace == "u32")
            self.expect("::")
            op = self.take()
            _check(op in ("min", "max"))
            self.expect("(")
            a = self.expr(env)
            self.expect(",")
            value = _call(op, a, self.expr(env))
            self.expect(")")
        while self.accept("."):
            op = self.take()
            _check(op in ("min", "max"))
            self.expect("(")
            value = _call(op, value, self.expr(env))
            self.expect(")")
        while self.peek() in _BINARY:
            op, strength = _BINARY[self.peek()]
            if strength < precedence:
                break
            self.take()
            value = _call(op, value, self.expr(env, strength + 1))
        return value

    def conditional(self, env):
        # Parentheses still open at the comparison surround the predicate,
        # unlike groups belonging entirely to the left operand.
        groups = 0
        if self.peek() == "(":
            for token in self.tokens[self.i:512]:
                if token in _COMPARE:
                    break
                groups += (token == "(") - (token == ")")
            for _ in range(groups):
                self.expect("(")
        a = self.expr(env)
        comparison = self.take()
        _check(comparison in _COMPARE)
        b = self.expr(env)
        for _ in range(groups):
            self.expect(")")
        yes = self.block(env)
        self.expect("else")
        no = self.conditional(env) if self.accept("if") else self.block(env)
        if comparison in (">", ">="):
            a, b = b, a
        if comparison == "!=":
            yes, no = no, yes
        op = _COMPARE[comparison]
        uses = a.uses | b.uses | (yes.uses & no.uses)
        if op != "ifeq":
            if (yes.term, no.term) == (a.term, b.term):
                return _Expr(_call("min", a, b).term, uses)
            if (yes.term, no.term) == (b.term, a.term):
                return _Expr(_call("max", a, b).term, uses)
        text = f"{op}({a.term},{b.term},{yes.term},{no.term})"
        _check(len(text) <= 256)
        return _Expr(text, uses)


def infer(source: str, endpoint: str) -> dict | None:
    """Return candidate scalar flags or None for ambiguous or unsupported code."""
    try:
        return method_parser(source, endpoint).method()
    except (_Unsupported, CheckError, RecursionError):
        return None
