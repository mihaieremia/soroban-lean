"""Security skills: format, deterministic selection, prompt wiring and receipts."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from srbl_core import skill_library
from srbl_core.execution import CheckError
from srbl_core import routing
from srbl_core.routing import Router

HERE = Path(__file__).resolve().parents[1]
REPO = HERE.parent
CLASSES = {"rounding", "authorization", "privileged-access", "money-flow", "entrypoint-arguments", "arithmetic", "replay-setup",
           "external-calls", "storage", "return-values", "approvals", "received-amounts",
           "aeneas-lean", "lean-proof", "lean-statements"}
DRAFT = {"hypothesis": "h", "references": [0], "scenarios": []}


class Library(unittest.TestCase):
    def test_every_class_ships_with_links_that_exist(self):
        skills = skill_library.load()
        self.assertEqual(set(skills), CLASSES | {"core"})
        self.assertEqual(skills["core"]["triggers"], [])
        for skill in skills.values():
            for section in ("## Checks", "## Theorem shapes", "## Counterexample hypotheses", "## Output"):
                self.assertIn(section, skill["body"], skill["name"])
            for link in skill["links"]:
                self.assertTrue((REPO / link).exists(), f"{skill['name']}: {link}")
            self.assertTrue(set(skill["stages"]) <= set(skill_library.STAGES))

    def test_parse_rejects_malformed_skills(self):
        good = (REPO / "cli/srbl_core/skills/storage.md").read_text()
        for bad in (good.replace("---\n", "", 1), good.replace("stages: [", "stages: [deploy, ", 1),
                    good.replace("version: 1", "version: one"), good + "x\n" * 60,
                    good.replace("links:", "extra: [a]\nlinks:")):
            with self.assertRaises(CheckError):
                skill_library.parse(bad)

    def test_selection_is_staged_triggered_and_deterministic(self):
        packet = dict(instruction="storage approve shares", rust="client.approve(&this, &s, &amount, &expiry);")
        chosen = [s["name"] for s in skill_library.select("review", packet)]
        self.assertEqual(chosen[0], "core")
        self.assertIn("approvals", chosen)
        self.assertLessEqual(len(chosen), 1 + skill_library.LIMIT)
        self.assertEqual(chosen, [s["name"] for s in skill_library.select("review", dict(reversed(packet.items())))])
        # The stage instruction is ours: it never triggers a skill.
        quiet = [s["name"] for s in skill_library.select("review", dict(instruction="approve shares", rust="x"))]
        self.assertEqual(quiet, ["core"])
        self.assertNotIn("approvals", [s["name"] for s in skill_library.select("intent", packet)])
        self.assertEqual(skill_library.select("review", packet, "off"), [])
        forced = [s["name"] for s in skill_library.select("review", dict(rust="x"), force=["rounding"])]
        self.assertEqual(forced, ["core", "rounding"])
        every = {s["name"] for s in skill_library.select("proof", {}, "all")}
        self.assertEqual(every, {n for n, s in skill_library.load().items() if "proof" in s["stages"]})
        with self.assertRaises(CheckError):
            skill_library.select("review", packet, force=["unknown"])

    def test_manifest_binds_library_and_rendered_text(self):
        chosen = skill_library.select("discover", dict(rust="from.require_auth();"))
        record = skill_library.manifest(chosen)
        self.assertEqual(record["library_sha256"], skill_library.library_digest())
        self.assertEqual([r["name"] for r in record["loaded"]], [s["name"] for s in chosen])
        text = skill_library.render(chosen)
        self.assertIn("## skill: core v1", text)
        self.assertIn(record["library_sha256"][:16], text)
        prompt, again = skill_library.compose("propose", "Draft a theorem for transfer_from")
        self.assertTrue(prompt.endswith("Draft a theorem for transfer_from"))
        self.assertEqual(skill_library.manifest([])["loaded"], [])

    def test_cli_lists_and_selects(self):
        def srbl(*argv):
            out = subprocess.run([sys.executable, "-B", str(HERE / "srbl.py"), "skills", *argv],
                                 capture_output=True, text=True, check=True).stdout
            return out
        listed = json.loads(srbl("list"))
        self.assertEqual(listed["sha256"], skill_library.library_digest())
        self.assertIn("## Checks", srbl("show", "rounding"))
        with tempfile.TemporaryDirectory() as tmp:
            packet = Path(tmp, "p.json")
            packet.write_text(json.dumps(dict(rust="assets = shares * total_assets / total_shares")))
            record = json.loads(srbl("select", "--stage", "discover", "--packet", str(packet)))
        self.assertIn("rounding", [r["name"] for r in record["loaded"]])


class Wiring(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        env = patch.dict("os.environ", {"PATH": "/bin", "HOME": str(self.root)}, clear=True)
        env.start()
        self.addCleanup(env.stop)
        process = patch("srbl_core.routing.subprocess.run")
        self.run_mock = process.start()
        self.addCleanup(process.stop)

    def test_receipts_record_skills_and_journal_binds_library(self):
        packet = dict(instruction="i", rust="spender.require_auth(); allowance")
        router = Router(self.root / "q", provider="recorded", responses=[DRAFT])
        self.assertEqual(router.request("discover", packet), DRAFT)
        summary = router.summary()
        self.assertEqual(summary["skills"]["library_sha256"], skill_library.library_digest())
        event, = summary["events"]
        self.assertEqual(event["skills"]["loaded"][0], "core")
        self.assertIn("authorization", event["skills"]["loaded"])
        with self.assertRaisesRegex(CheckError, "provider or fixture changed"):
            Router(self.root / "q", provider="recorded", responses=[DRAFT], skills="off").request("discover", packet)
        bare = Router(self.root / "bare", provider="recorded", responses=[DRAFT], skills="off")
        bare.request("discover", packet)
        self.assertEqual(bare.summary()["events"][0]["skills"]["loaded"], [])

    def test_live_prompt_carries_skills_before_the_request(self):
        auth = dict(loggedIn=True, authMethod="claude.ai", apiProvider="firstParty", subscriptionType="max")
        envelope = dict(is_error=False, subtype="success", total_cost_usd=0.1, result=json.dumps(DRAFT))
        def result(data):
            return subprocess.CompletedProcess([], 0, json.dumps(data))
        packet = dict(instruction="i", rust="client.approve(&this, &s, &amount, &e);")
        for mode, expected in (("auto", True), ("off", False)):
            self.run_mock.side_effect = [result(auth), result(envelope)]
            router = Router(self.root / mode, provider="claude", permit=lambda s, p: True,
                            synthetic_root=self.root, max_usd=1, skills=mode)
            router.request("discover", packet)
            prompt = self.run_mock.call_args.kwargs["input"]
            self.assertEqual("SECURITY SKILLS" in prompt, expected)
            self.assertEqual("## skill: approvals" in prompt, expected)
            self.assertEqual(json.loads(prompt.splitlines()[-1]), dict(stage="discover", packet=packet))

    def test_codex_model_and_config_are_explicit_and_journaled(self):
        def answer(cmd, **opts):
            Path(cmd[cmd.index("--output-last-message") + 1]).write_text(json.dumps(DRAFT))
            return subprocess.CompletedProcess(cmd, 0, "")
        self.run_mock.side_effect = answer
        router = Router(self.root / "codex", provider="codex", permit=lambda s, p: True, synthetic_root=self.root,
                        model="model-a", provider_config=["daybreak=true"])
        router.request("discover", dict(rust="x"))
        cmd, = self.run_mock.call_args.args
        self.assertIn("--ignore-user-config", cmd)
        self.assertEqual(cmd[cmd.index("-m") + 1], "model-a")
        self.assertEqual(cmd[cmd.index("-c") + 1], "daybreak=true")
        self.assertEqual((router.summary()["model"], router.summary()["config"]),
                         ("model-a", ["daybreak=true", "daybreak=true"]))
        pinned = Router(self.root / "pinned", provider="codex", permit=lambda s, p: True, synthetic_root=self.root)
        pinned.request("discover", dict(rust="z"))
        cmd, = self.run_mock.call_args.args
        self.assertEqual(cmd[cmd.index("-m") + 1], routing.CODEX_MODEL)
        self.assertEqual(pinned.summary()["config"], list(routing.CODEX_CONFIG))
        with self.assertRaisesRegex(CheckError, "provider or fixture changed"):
            Router(self.root / "codex", provider="codex", permit=lambda s, p: True, synthetic_root=self.root,
                   model="model-b").request("discover", dict(rust="y"))
        for bad in (dict(model="m; rm"), dict(provider_config=["x=$(id)"]), dict(provider_config=["--flag"])):
            with self.assertRaises(CheckError):
                Router(self.root / "bad", provider="codex", permit=lambda s, p: True, synthetic_root=self.root, **bad)
        with self.assertRaises(CheckError):
            Router(self.root / "bad", provider="recorded", responses=[DRAFT], model="m")



class Packets(unittest.TestCase):
    def test_macro_bang_stays_on_its_name(self):
        from srbl_core.discovery_context import render
        tokens = ["assert", "!", "(", "!", "s", ".", "has", "(", ")", ")", ";", "a", "!=", "b", ";", "v", "!", "[", "]"]
        self.assertEqual(render(tokens), "assert! ( ! s . has ( ) ) ; a != b ; v! [ ]")


if __name__ == "__main__":
    unittest.main()
