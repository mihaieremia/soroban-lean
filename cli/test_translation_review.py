"""Portable controls for the second pass over Charon edges and Aeneas definitions."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core.execution import CheckError
from srbl_core.translation_review import review


def declaration(name, line, body):
    return f"""/-- [p::{{p::Cap}}::{name}]:
    Source: 'src/lib.rs', lines {line}:1-{line}:52
    Visibility: public -/
def Cap.{name}
  (x : Std.U32) : Result Std.U32 := do
  {body}

"""


def fn(fid, name, line, calls):
    span = dict(beg=dict(line=line, col=1), end=dict(line=line, col=52))
    return dict(id=fid, path="p::"+name, span=span, file="src/lib.rs", local=True, public=True,
                body_available=True, unresolved_calls=0, calls=calls)


class Review(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        base = Path(work.name)
        self.lean = base / "lean"
        self.original = base / "scan/EndpointScan/Funs.lean"
        self.scoped = self.lean / "EndpointScan/Funs.lean"
        self.report = self.lean / "translation-review.json"
        self.text = ("namespace p\n" + declaration("limit", 3, "Cap.bound x") +
                     declaration("bound", 5, "ok x") + "end p\n")
        for path in (self.original, self.scoped):
            path.parent.mkdir(parents=True)
            path.write_text(self.text)
        self.scan = [fn(1, "__Cap__limit__invoke_raw", 1, [2]), fn(2, "limit", 3, [3]), fn(3, "bound", 5, [])]
        self.local = [fn(13, "bound", 5, []), fn(11, "limit", 3, [13])]
        self.origin = dict(rust="p::limit", file="src/lib.rs", artifact=str(self.original),
                           span=self.scan[1]["span"], llbc_id=2, dispatchers=[self.scan[0]["path"]])

    def check(self):
        with patch("srbl_core.translation_review.source_inventory", side_effect=[self.scan, self.local]):
            return review(self.lean, self.origin, "p.Cap.limit", ["p::Cap::limit"])

    def test_independent_of_llbc_numbering(self):
        result = self.check()
        self.assertEqual(result["status"], "matched")
        self.assertEqual(result["correspondence"], "open")
        self.assertEqual(result["declarations"][1]["calls"], ["p.Cap.bound"])
        self.assertEqual(result, json.loads(self.report.read_text()))
        self.assertNotIn(str(self.lean.parent), self.report.read_text())

    def test_changed_helper(self):
        self.scoped.write_text(self.text.replace("ok x", "ok 0#u32"))
        with self.assertRaisesRegex(CheckError, "translations disagree"):
            self.check()
        self.assertEqual(json.loads(self.report.read_text())["status"], "blocked")

    def test_changed_call_edge(self):
        self.local[1]["calls"] = []
        with self.assertRaisesRegex(CheckError, "translations disagree"):
            self.check()

    def test_changed_dispatcher(self):
        self.scan[0]["calls"] = [3]
        with self.assertRaisesRegex(CheckError, "dispatcher call"):
            self.check()

    def test_unknown_dependency(self):
        self.local[0]["calls"] = [44]
        with self.assertRaisesRegex(CheckError, "open dependency"):
            self.check()

    def test_ambiguous_source(self):
        self.scoped.write_text(self.text + self.text)
        with self.assertRaisesRegex(CheckError, "ambiguous"):
            self.check()

    def test_named_caller_is_not_an_sdk_dispatcher(self):
        self.scan[0]["path"] = "p::other"
        self.origin["dispatchers"] = ["p::other"]
        with self.assertRaisesRegex(CheckError, "dispatcher call"):
            self.check()
