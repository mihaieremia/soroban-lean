"""Production scope controls using temporary synthetic sources and mocked dispatch."""
from argparse import Namespace
from hashlib import sha256
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core import hybrid, provider_authorization as auth
from srbl_core.evidence import fingerprint
from srbl_core.execution import CheckError, digest
from srbl_core.infer import _tokens
from srbl_core.routing import Router


class ProductionAuthorization(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name).resolve()
        self.root = self.base / "workspace"
        self.root.mkdir()
        (self.root / "Cargo.toml").write_text("[workspace]")
        (self.root / "Cargo.lock").write_text("# local")
        packages = []
        for name in ("contracts", "mock"):
            pkg = self.root / name
            (pkg / "src").mkdir(parents=True)
            (pkg / "Cargo.toml").write_text("[package]")
            entry = pkg / "src/lib.rs"
            entry.write_text("mod nested;")
            packages.append(dict(id=name, name=name, manifest_path=str(pkg / "Cargo.toml"),
                                 targets=[dict(src_path=str(entry), crate_types=["cdylib"])]))
        meta = dict(workspace_root=str(self.root), packages=packages, workspace_members=["contracts", "mock"])
        metadata = patch.object(auth, "cargo_metadata", return_value=meta)
        metadata.start()
        self.addCleanup(metadata.stop)
        self.method = self.root / "contracts/src/nested.rs"
        self.method.write_text('impl Order for Market { fn cap(n: u32) -> u32 { /* omitted */ adjust(n) } }')
        self.helper = self.root / "contracts/src/math.rs"
        self.helper.write_text('fn adjust(n: u32) -> u32 { n }')
        self.external = self.root / "mock/src/other.rs"
        self.external.write_text("fn other() { }")
        self.design = self.base / "requirements.md"
        self.design.write_text("cap: Return the quantity.\n")
        self.spec = self.base / "spec.json"
        self.spec.write_text(json.dumps(dict(properties=[dict(id="r", description="The same quantity.")])))
        self.args = Namespace(repository=True, repo_packages=["contracts"], provider="claude", mode="hybrid",
                              synthetic_root=None, workspace=self.root, spec=self.spec, design=self.design,
                              authorization=self.base / "authorization.json", soroban_lean=self.base / "tool",
                              responses=None, attempts=2, budget=60, timeout=10, max_requests=8)
        self.out = self.base / "trial"
        self.scope = auth.manifest(self.root, self.args.repo_packages, spec=self.spec, design=self.design)
        self.args.authorization.write_text(json.dumps(self.scope))
        self.gate = auth.load(self.args, self.out)
        self.packet = dict(target="contracts::cap", abi=dict(name="cap", inputs=[], outputs=["u32"]),
                           citation="rust#contracts::cap sha256=" + digest(self.method),
                           rust="fn cap ( n : u32 ) -> u32 { adjust ( n ) }", instruction="Propose",
                           helpers=[dict(citation="rust#h1 sha256=" + digest(self.helper),
                                         rust=" ".join(_tokens(self.helper.read_text())))],
                           context_sha256="b"*64, incomplete=False)
        self.guard = patch("srbl_core.routing._claude", side_effect=AssertionError)
        self.transport = self.guard.start()
        self.addCleanup(self.guard.stop)

    def test_exact_dispatch_and_replay(self):
        router = hybrid._router(self.args, self.out)
        self.assertEqual(router.identity["authorization_sha256"], digest(self.args.authorization))
        with patch.object(router, "_response", return_value={"hypothesis": "return n"}) as stub:
            self.assertEqual(router.request("discover", self.packet), {"hypothesis": "return n"})
            stub.assert_called_once()
        self.args.authorization.unlink()
        self.assertEqual(Router(self.out / "queue").request("discover", self.packet), {"hypothesis": "return n"})
        self.transport.assert_not_called()

    def test_no_implicit_authorization(self):
        for changes in (dict(repository=False), dict(provider="offline"), dict(mode="offline"),
                        dict(synthetic_root=self.root), dict(repo_packages=[]), dict(design=None),
                        dict(spec=None), dict(repo_packages=["mock"])):
            with self.subTest(changes=changes), self.assertRaises(CheckError):
                auth.load(Namespace(**(vars(self.args) | changes)), self.out)
        self.assertIsNone(auth.load(Namespace(), self.out))
        with self.assertRaises(CheckError):
            Router(self.out, provider="recorded", responses=[], authorization=self.gate)
        with self.assertRaises(CheckError):
            Router(self.out, provider="claude", synthetic_root=self.root, authorization=self.gate, permit=lambda *_: True)

    def test_changed_files_stop_dispatch(self):
        router = hybrid._router(self.args, self.out)
        for file in (self.design, self.spec, self.method, self.helper, self.root / "Cargo.lock",
                     self.root / "contracts/Cargo.toml", self.args.authorization):
            old = file.read_bytes()
            file.write_bytes(old + b"\n")
            with self.subTest(file=file), self.assertRaises(CheckError):
                router.request("discover", self.packet)
            file.write_bytes(old)
        new_file = self.method.with_name("another.rs")
        new_file.touch()
        with self.assertRaises(CheckError):
            router.request("discover", self.packet)
        self.assertEqual(router.summary()["requests"], 0)
        self.transport.assert_not_called()

    def test_reject_links_even_when_bytes_match(self):
        outside = self.base / "elsewhere.rs"
        outside.write_bytes(self.helper.read_bytes())
        self.helper.unlink()
        self.helper.symlink_to(outside)
        with self.assertRaises(CheckError):
            self.gate.check("discover", self.packet)
        self.helper.unlink()
        self.helper.write_bytes(outside.read_bytes())
        (self.helper.parent / "other").symlink_to(self.external.parent, target_is_directory=True)
        with self.assertRaises(CheckError):
            auth.load(self.args, self.out)

    def test_stage_and_source_scope(self):
        router = hybrid._router(self.args, self.out)
        self.gate.check("review", dict(self.packet, claim=dict(hypothesis="Return n", references=[0])))
        for stage in ("proof", "build_repair", "discover_extra", "propose"):
            with self.subTest(stage=stage), self.assertRaises(CheckError):
                router.request(stage, self.packet)
        other = dict(citation="rust#h1 sha256=" + digest(self.external), rust="fn other ( ) { }")
        for update in (dict(helpers=[other]), dict(target="mock::cap"), dict(rust="omitted"),
                       dict(citation="rust#contracts::other sha256=" + digest(self.method)),
                       dict(helpers=[dict(self.packet["helpers"][0], file="other.rs")]),
                       dict(diagnostics="not permitted"), dict(rust="fn hidden ( ) { }")):
            with self.subTest(update=update), self.assertRaises(CheckError):
                router.request("discover", dict(self.packet, **update))
        self.assertEqual(router.summary()["requests"], 0)
        self.transport.assert_not_called()

    def test_document_citations(self):
        request = dict(target="contracts::cap", abi=self.packet["abi"], id="r", instruction="Interpret")
        design = dict(request, citation="design#L1 sha256=" + sha256(self.design.read_text().encode()).hexdigest(),
                      description=self.design.read_text().strip())
        spec = dict(request, citation="spec#/properties/0 sha256=" + fingerprint(json.loads(self.spec.read_text())),
                    description="The same quantity.")
        for item in (design, spec):
            self.gate.check("propose", item)
            self.gate.check("review", dict(item, claim=dict(domain="all")))
            for edit in (dict(description="Another rule"), dict(citation="unapproved"), dict(raw="workspace")):
                with self.assertRaises(CheckError):
                    self.gate.check("propose", dict(item, **edit))

    def test_manifest_in_workspace_refused(self):
        path = self.root / "authorization.json"
        self.args.authorization.rename(path)
        self.args.authorization = path
        with self.assertRaisesRegex(CheckError, "outside"):
            auth.load(self.args, self.out)
