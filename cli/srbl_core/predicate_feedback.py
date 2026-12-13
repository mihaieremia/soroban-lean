"""Bounded, closed-vocabulary diagnostics for rejected JSON drafts.

Only local validation can accept a revision. The rejected answer, raw error,
ABI names, source text and Lean output never enter these diagnostics.
"""
import re

from .execution import CheckError
from .typed_rule import _ARITH, _COMPARE, _FAILURES


_SORTS = {"int", "prop", "vec", "bytes", "map", "entry", "option"}
_PATH = {"requires", "ensures", "forall", "exists", "in", "where", "key", "value",
         "len", "is_some", "first", "last", "not", "and", "or", "at", "implies",
         "min", "max", *_COMPARE, *_ARITH}
_PRED = "/predicate"
_TYPED = _PRED + "/typed"
_RETRY = "Preserve the complete cited rule, domain and effects. Return null if unsupported."
_STOP = "Leave this requirement open."


def _issue(code, path, expected, *, retryable=True, found=None, hint=None):
    item = dict(code=code, path=path, expected=expected, retryable=retryable,
                hint=hint or (_RETRY if retryable else _STOP))
    if found is not None:
        item["found"] = found
    return item


def _location(error):
    # A rejected expression can contain arbitrary operator names. Report only
    # the prefix of its JSON pointer consisting of known grammar tokens.
    path = _TYPED
    for part in getattr(error, "typed_path", ())[:68]:
        if (type(part) is int and 0 <= part <= 512) or (isinstance(part, str) and part in _PATH):
            path += "/" + str(part)
        else:
            break
    return path


_TYPED_ERRORS = {
    "unknown ABI argument": ("argument", "an exact input name from the supplied ABI"),
    "invalid typed rule identifier": ("identifier", "an ASCII identifier starting with a letter or underscore"),
    "unknown quantifier variable": ("binding", "a variable bound by an enclosing forall or exists"),
    "variable shadows a name": ("shadowing", "a fresh binder distinct from all inputs and enclosing binders"),
    "unused quantifier variable": ("unused_binder", "a quantified condition that uses its bound variable"),
    "expected in, as and where": ("quantifier", "an object with exactly in, as and where"),
    "expected a collection": ("collection", "bytes, vec<u32> or map<u32,u32>"),
    "empty typed rule domain": ("empty_domain", "jointly satisfiable preconditions within the ABI ranges"),
    "postcondition ignores the returned value": ("unused_result", "a postcondition observing the returned value"),
    "precondition references a result": ("result_in_guard", "preconditions over inputs alone"),
    "identical comparison operands": ("vacuous", "a meaningful comparison with distinct operands"),
    "expected a single result": ("result", 'use {"result":true} for one output or {"new":0}, {"new":1} for a pair'),
    "invalid result index": ("component", "a zero-based result index within the ABI output"),
    "expected a positive literal or guarded positive argument divisor":
        ("divisor", "a positive integer literal or a postcondition divisor proven positive by requires"),
    "integer literal exceeds 256 bits": ("literal", "an integer with at most 256 bits of magnitude"),
    "typed rule exceeds expression limits": ("size", "at most 512 expression nodes and depth 32"),
    "expected two operands": ("arity", "a binary operator with a two-element array"),
    "expected at least two predicates": ("arity", "an array of 2 to 512 propositions"),
    "expected one typed expression operator": ("expression", "one operator per object or a boolean or integer literal"),
    "unsupported typed expression": ("operator", "a supported typed operator, including at, first or last for vectors"),
}


def _typed(error):
    text = str(error)
    path = _location(error)
    match = re.fullmatch(r"expected ([a-z]+), found ([a-z]+)", text)
    if match and set(match.groups()) <= _SORTS:
        return _issue("sort", path, match[1], found=match[2])
    if text == "incompatible comparison operands":
        sorts = getattr(error, "operand_sorts", ())
        pair = list(sorts) if len(sorts) == 2 and set(sorts) <= _SORTS else None
        return _issue("comparison", path, "same sorts for eq/ne and two integers for ordering", found=pair)
    if text in _TYPED_ERRORS:
        code, expected = _TYPED_ERRORS[text]
        return _issue(code, path, expected)
    if text == "unsupported Aeneas failure":
        return _issue("failure", _TYPED + "/fails", list(_FAILURES))
    if text == "expected a list of preconditions":
        return _issue("preconditions", _TYPED + "/requires", "an array of propositions")
    if text == "expected nonempty postconditions":
        return _issue("postconditions", _TYPED + "/ensures", "a nonempty array of propositions")
    if text in ("expected one of ensures or fails and optional requires",
                "typed predicate must contain exactly: typed"):
        return _issue("typed_shape", _TYPED, "only one of ensures or fails and optional requires")
    return _issue("unsupported", _TYPED, "a supported typed ABI and rule", retryable=False)


def diagnose(response, abi, error):
    """Explain one rejected proposal. Unknown failures do not authorize a retry."""
    text = str(error)
    if text in ("proposal changes an existing predicate", "claim conflicts with deterministic interpretation",
                "requirement is not available for proposal", "cannot replace an existing or unresolved target"):
        return _issue("conflict", _PRED, "the frozen interpretation", retryable=False)
    if isinstance(response, dict) and "predicate" in response and response["predicate"] is None:
        return _issue("abstained", _PRED, "a complete interpretation", retryable=False)
    if not isinstance(response, dict) or response.keys() != {"predicate", "domain", "assumptions"}:
        return _issue("shape", "", "a JSON object with exactly predicate, domain and assumptions")
    if response["assumptions"] != []:
        return _issue("assumptions", "/assumptions", [],
                      hint="Never move additional assumptions into preconditions. Return null if required.")
    predicate = response["predicate"]
    if not isinstance(predicate, dict):
        return _issue("predicate", _PRED, "an operation or typed object")
    if text == "proposal narrows an explicit total domain":
        return _issue("total_domain", _PRED, "a predicate covering all inputs",
                      hint="Keep total coverage. Implicit arithmetic bounds and extra preconditions restrict the domain.")
    if text == "proposal contradicts required success":
        return _issue("success", _PRED, "successful execution and the complete required postcondition")
    if text in ("proposal domain disagrees with compiled rule", "source discovery domain mismatch"):
        from .hybrid_review import _compile
        try:
            domain = _compile(predicate, abi)["domain"]
        except (CheckError, ValueError, TypeError, KeyError, AttributeError):
            return _issue("unsupported", _PRED, "a compilable predicate", retryable=False)
        return _issue("domain", "/domain", domain,
                      hint="This label describes the rejected predicate. Never narrow the requirement to fit it.")
    if "typed" in predicate:
        return _typed(error)
    if text in ("expected two u32 inputs", "expected a u32 result", "expected fee ABI"):
        return _issue("abi", _PRED, "a typed rule matching the actual ABI types and output components")
    if text == "expected a fee denominator between 2 and 4294967295":
        return _issue("denominator", _PRED + "/denominator", "an integer from 2 to 4294967295")
    if predicate.get("operation") == "expr":
        formula = {
            "literal exceeds u32": "u32 literals between 0 and 4294967295",
            "use at most 15 calls": "a formula rooted at a supported operation with at most 15 calls",
            "no in-domain witness found, supply a valid --observation":
                "a witnessed domain satisfying every intermediate arithmetic bound",
            "supply --formula, e.g. add(min(x,y),x)": "a formula string of at most 256 characters",
            "use decimal integers without spaces": "decimal literals with no internal spaces",
            "supply only operation expr and formula": "only operation expr and formula",
        }
        if text in formula:
            return _issue("formula", _PRED + "/formula", formula[text])
        if text in ("incomplete formula", "extra operands in formula", "unknown formula operand",
                    "expected a formula using x, y and u32 literals"):
            return _issue("formula", _PRED + "/formula",
                          "binary min/max/add/sub/mul or four-argument iflt/ifle/ifeq over x, y and u32 literals")
    if text in ("expected a closed operation or typed rule", "expected an operation",
                "unexpected rule fields", "unsupported operation"):
        return _issue("operation", _PRED, "min, max, add, sub, mul, expr, fee-floor, fee-ceiling or a typed rule")
    return _issue("unsupported", _PRED, "a supported rule", retryable=False)
