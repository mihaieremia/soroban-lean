from argparse import Namespace
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core.agents import assist, STEPS
from srbl_core.execution import CheckError, digest


class Advisory(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        fee = Path(__file__).resolve().parents[1] / "examples/fee-split"
        self.lock = fee / "additional/theorems.lock.json"
        self.args = Namespace(manifest=fee / "exact-fee.json", property="exact-fee", provider="prompt",
                              model=None, max_calls=0, timeout=5, fixture=None, resume=False, out=self.root / "run")

    @patch("srbl_core.agents.provider_complete")
    def test_preview_fixture(self, provider):
        before = digest(self.lock)
        self.assertEqual(assist(self.args)["completed"], list(STEPS))
        self.args.out = self.root / "fixture"
        self.args.fixture = self.root / "fixture.json"
        self.args.fixture.write_text(json.dumps(dict.fromkeys(STEPS, "approved")))
        self.assertEqual(assist(self.args)["review"], "required")
        self.assertEqual(digest(self.lock), before)
        provider.assert_not_called()

    @patch("srbl_core.agents.provider_complete")
    def test_retry(self, provider):
        for name in ("codex", "claude"):
            self.args.provider = name
            self.args.out = self.root / name
            self.args.resume = False
            self.args.max_calls = 7
            provider.side_effect = ["ok", KeyboardInterrupt(), CheckError("offline"), *(["ok"] * 4)]
            self.assertEqual(assist(self.args)["status"], "cancelled")
            self.args.resume = True
            self.assertEqual(assist(self.args)["status"], "open")
            self.assertEqual(assist(self.args)["calls"], 7)
            self.assertEqual(assist(self.args)["status"], "draft")

    @patch("srbl_core.agents.provider_complete", return_value="draft")
    def test_cost(self, provider):
        self.args.provider = "codex"
        with self.assertRaises(CheckError):
            assist(self.args)
        self.args.max_calls = 1
        self.assertEqual(assist(self.args)["status"], "budget_exhausted")
        self.args.resume = True
        self.assertEqual(assist(self.args)["status"], "budget_exhausted")
        provider.assert_called_once()
