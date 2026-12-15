"""Registry metadata controls. Direct execution adds an actual offline Lean replay."""
import hashlib
import json
from pathlib import Path
import sqlite3
import tempfile
import unittest

from srbl_core import theorem_registry as registry
from srbl_core.execution import CheckError, digest, run
from srbl_core.lean import statement_hashes, theorem_commands
from srbl_core.theorem_dependencies import invalidate, profile


def macro(source="a"):
    row = dict(status="captured", sdk_version="30.0.0", compiler_version="rustc 1.94.0",
               features=["testutils"], target="native", expanded_sha256="b" * 64,
               dependency_sha256="c" * 64, source_sha256=source * 64)
    row["sha256"] = hashlib.sha256(json.dumps(row, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    return row


class IndexTests(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.registry = self.root / "index"
        self.profile = profile(rust_sha256="a" * 64, sdk_version="30.0.0", host_version="30.0.1",
                               compiler_version="rustc 1.94.0", features=["testutils"], target="native",
                               expansion_sha256="b" * 64, lean_toolchain="lean v4")
        self.base = dict(assumptions=["canonical inputs"], dependencies={})
        self.files("Position.encode")

    def files(self, name):
        self.paths = [self.root / p for p in ("initial.lean", "replay.lean", "initial.log", "replay.log")]
        for path in self.paths[:2]:
            path.write_text(theorem_commands([name], True) + "\n#assert_module_standard_axioms\n")
        for path in self.paths[2:]:
            path.write_text("SRBL_THEOREM_TYPE " + json.dumps(dict(name=name, type="synthetic control"))
                            + "\nModule: 1 declarations audited; axioms used: []\n")
        self.pins = statement_hashes(self.paths[2], [name])
        self.query = (name, self.pins[name])

    def publish(self, **changes):
        return registry.publish(self.registry, self.profile, *self.paths, self.pins,
                                **{**self.base, **changes})

    def test_exact_lookup_always_requires_replay(self):
        self.assertEqual(registry.lookup(self.registry, self.profile, *self.query, **self.base), [])
        self.assertFalse(self.registry.exists())
        ids = self.publish()
        self.assertEqual(self.publish(), ids)
        result, = registry.lookup(self.registry, self.profile, *self.query, **self.base)
        self.assertEqual(result["id"], ids[self.query[0]])
        self.assertEqual(result["replay"], "required")
        self.assertEqual(result["host_correspondence"], "open")
        for change in (dict(features=[]), dict(target="wasm32v1-none"), dict(lean_toolchain="lean v5")):
            self.assertEqual(registry.lookup(self.registry, {**self.profile, **change}, *self.query,
                                             **self.base), [])
        self.assertEqual(registry.lookup(self.registry, self.profile, *self.query,
                                         assumptions=[], dependencies={}), [])

    def test_inheritance_invalidation_and_retirement(self):
        first = self.publish()
        replacement = self.publish(assumptions=["ordered and canonical"])
        self.files("Position.valid")
        old = self.publish(dependencies=first, assumptions=[])
        new = self.publish(dependencies=replacement, assumptions=[])
        graph = registry.snapshot(self.registry, old)
        self.assertEqual(graph["Position.valid"]["inherited_assumptions"], self.base["assumptions"])
        self.assertEqual(set(invalidate(graph, registry.snapshot(self.registry, new))),
                         {"Position.encode", "Position.valid"})
        with self.assertRaisesRegex(CheckError, "missing theorem dependency"):
            self.publish(dependencies={"Absent": "f" * 64})
        with self.assertRaisesRegex(CheckError, "depend on itself"):
            self.publish(dependencies=old)

    def test_dependency_control(self):
        for log in self.paths[2:]:
            log.write_text(log.read_text() + "SRBL_THEOREM_USES " + json.dumps(
                dict(name=self.query[0], imports=["Int.add"], edges=[])) + "\n")
        for source in self.paths[:2]:
            source.write_text(source.read_text() + registry.dependency_commands([self.query[0]]))
        self.paths[3].write_text(self.paths[3].read_text().replace("Int.add", "Int.sub"))
        with self.assertRaisesRegex(CheckError, "dependencies changed"):
            self.publish()
        for log in self.paths[2:]:
            log.write_text(log.read_text().replace("Int.sub", "Int.add").replace(
                '"edges": []', '"edges": ["Position.encode"]'))
        with self.assertRaisesRegex(CheckError, "cyclic theorem"):
            self.publish()
        self.assertFalse(self.registry.exists())

    def test_stale_data(self):
        self.publish()
        with sqlite3.connect(self.registry / "theorems-v1.sqlite") as db:
            db.execute("UPDATE proofs SET source=?", (b"other",))
        with self.assertRaisesRegex(CheckError, "source missing or changed"):
            registry.lookup(self.registry, self.profile, *self.query, **self.base)

    def test_fails_closed(self):
        with self.assertRaisesRegex(CheckError, "independent replay"):
            registry.publish(self.registry, self.profile, self.paths[0], self.paths[0],
                             *self.paths[2:], self.pins, **self.base)
        self.paths[3].write_text(self.paths[3].read_text() + "CodecProof:1:1: error: failed\n")
        with self.assertRaisesRegex(CheckError, "unaudited"):
            self.publish()
        self.files("Position.encode")
        self.paths[1].write_text("different")
        with self.assertRaisesRegex(CheckError, "source changed"):
            self.publish()
        self.files("Position.encode")
        self.pins["Position.encode"] = "0" * 64
        with self.assertRaisesRegex(CheckError, "theorem type changed"):
            self.publish()
        self.assertFalse(self.registry.exists())


if __name__ == "__main__":
    class ReplayTests(unittest.TestCase):
        def test_cross_contract_model_recheck(self):
            library = Path(__file__).resolve().parents[2]
            with tempfile.TemporaryDirectory() as work:
                root = Path(work)
                registry_dir = root / "index"
                name = "Position.roundtrip"
                names = [name, "Position.used"]
                code = ("import SorobanLean.ProofAudit\n"
                        "theorem Position.roundtrip (x : Nat) : id x = x := rfl\n"
                        "theorem Position.used (x : Nat) : id x = x := Position.roundtrip x\n"
                        + theorem_commands(names, True) + "\n" + registry.dependency_commands(names)
                        + "\n#assert_module_standard_axioms\n")
                for stage in ("initial", "replay"):
                    folder = root / stage
                    folder.mkdir()
                    path = folder / "CodecProof.lean"
                    path.write_text(code)
                    run(["lake", "env", "lean", "--root", folder, path], library,
                        folder / "CodecProof.log", timeout=90)
                replay = dict(status="replayed", assumptions=["model only"],
                              statements=statement_hashes(root / "initial/CodecProof.log", names),
                              source="initial/CodecProof.lean", replay_source="replay/CodecProof.lean",
                              log="initial/CodecProof.log", replay_log="replay/CodecProof.log",
                              proof=digest(path), lean_toolchain=run(["lean", "--version"], library).strip(),
                              dependencies={"SorobanLean/ProofAudit.lean": digest(library / "SorobanLean/ProofAudit.lean")})

                def register(subject=macro()):
                    return registry.register_codec(library, registry_dir, subject, replay, root, "30.0.0")

                first = register()
                self.assertEqual(first["status"], "indexed", first)
                self.assertFalse(first["rechecked"])
                second = register(macro("d"))
                self.assertEqual(second["rechecked"], names)
                graph = registry.snapshot(registry_dir, {"Position.used": second["entries"]["Position.used"]})
                self.assertEqual(graph["Position.used"]["dependencies"], [name])
                self.assertIn("Nat", graph[name]["imported_constants"])
                self.assertNotEqual(second["entries"], first["entries"])
                self.assertEqual(second["sdk_correspondence"], "open")
                self.assertEqual(register(dict(macro(), features=[]))["status"], "open")
                from srbl_core.macro_resolution import fingerprint
                (root / "contract.rs").write_text("struct Position;")
                capture = macro()
                capture["inputs"] = {"contract.rs": digest(root / "contract.rs")}
                capture["source_sha256"] = fingerprint(capture["inputs"])
                for key, file in (("expanded_sha256", "expanded.rs"), ("mir_sha256", "typed.mir"),
                                  ("dependency_sha256", "dependencies.txt")):
                    (root / file).write_text(file)
                    capture[key] = digest(root / file)
                del capture["sha256"]
                capture["sha256"] = fingerprint(capture)

                def with_capture():
                    return registry.register_codec(library, registry_dir, capture, replay, root, "30.0.0",
                                                   workspace=root, capture_dir=root)

                self.assertEqual(with_capture()["status"], "indexed")
                (root / "typed.mir").write_text("changed")
                self.assertIn("macro artifact changed", with_capture()["reason"])
                (root / "contract.rs").write_text("changed")
                self.assertIn("source inputs changed", with_capture()["reason"])
                replay["dependencies"]["SorobanLean/ProofAudit.lean"] = "0" * 64
                self.assertEqual(register()["status"], "open")

    unittest.main()
