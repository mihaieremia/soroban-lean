"""Mutation tests for the production evidence gate. No production runners patched."""
from copy import deepcopy
import io
import os
from pathlib import Path
import tarfile
import tempfile
import unittest

from check import (DUTIES, HERE, audit, boot, check, closed_plan, coverage, lean,
                   read, statements, verify_sources)
from inventory import INDEX, digest, inventory, verify_tree


def interface():
    # Build ABI-shaped test data from the index. The real replay reads env.json.
    groups = {}
    for key, (name, args, result, _) in read(INDEX).items():
        module, export = key.split(".")
        groups.setdefault(module, []).append(dict(name=name, export=export,
                                                args=[dict(type=t) for t in args], **{"return": result}))
    return {"modules": [dict(name=m, export=m, functions=rows) for m, rows in groups.items()]}


class Inventory(unittest.TestCase):
    def setUp(self):
        self.index = read(INDEX)
        self.api = interface()

    def test_components_never_count(self):
        rows = inventory(self.api, self.index)
        components = read(HERE / "pins.json")["components"]
        counts, result = coverage(rows, components, {})
        self.assertEqual(counts, {"proved": 0, "total": 200, "open": 200})
        self.assertTrue(all(r["status"] == "open" and r["certificate"] is None for r in result))
        self.assertTrue(all(set(r["duties"]) == set(DUTIES) for r in result))
        self.assertEqual(sum(r["model_reference"] is not None for r in result), 200)

    def test_duplicate_and_missing(self):
        self.api["modules"].append(self.api["modules"][0])
        with self.assertRaisesRegex(ValueError, "duplicate production import"):
            inventory(self.api, self.index)
        self.api["modules"].pop()
        self.api["modules"].pop()
        with self.assertRaisesRegex(ValueError, "wrong protocol"):
            inventory(self.api, self.index)

    def test_wrong_abi(self):
        self.index["x.3"][2] = "U64Val"
        with self.assertRaisesRegex(ValueError, "stale ABI"):
            inventory(self.api, self.index)

    def test_stale_boundary(self):
        pins = read(HERE / "pins.json")
        pins["sources"]["experiments/universal/BOUNDARY.md"] = "0"*64
        with self.assertRaisesRegex(ValueError, "source changed"):
            verify_sources(pins)

    def test_mutated_crate(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            src = root / "src/index/subject"
            src.mkdir(parents=True)
            file = src / "lib.rs"
            file.write_bytes(b"pub fn original() {}")
            archive = root / "cache/index/subject.crate"
            archive.parent.mkdir(parents=True)
            with tarfile.open(archive, "w:gz") as crate:
                item = tarfile.TarInfo("subject/lib.rs")
                item.size = len(file.read_bytes())
                crate.addfile(item, io.BytesIO(file.read_bytes()))
            locked = digest(archive)
            self.assertEqual(verify_tree(src, locked), 1)
            file.write_bytes(b"pub fn changed() {}")
            with self.assertRaisesRegex(ValueError, "source disagrees"):
                verify_tree(src, locked)
            with self.assertRaisesRegex(ValueError, "crate checksum"):
                verify_tree(src, "0"*64)


class ProofPolicy(unittest.TestCase):
    def test_reject_reused_destination(self):
        with tempfile.TemporaryDirectory() as work:
            stale = Path(work) / "report.json"
            stale.write_text('{"status":"complete"}')
            with self.assertRaises(FileExistsError):
                check(Path(work))

    def test_weaker_checked_statement(self):
        with tempfile.TemporaryDirectory() as work:
            out = Path(work)
            env = dict(os.environ, LEAN_PATH=str(out / "base"), LEAN_NUM_THREADS="2")
            boot(out / "base", env)
            directory = out / "probe"
            directory.mkdir()
            source = directory / "Probe.lean"
            obj = directory / "Probe.olean"

            def produce(claim):
                source.write_text("import SorobanLean.ProofAudit\n"
                                  f"theorem Probe.checked : {claim} := by intros; rfl\n"
                                  "#emit_soroban_theorem_type Probe.checked\n")
                return statements(lean(source, directory, env, directory, obj))

            expected = produce("∀ n : Nat, n = n")
            plan = dict(modules=["Probe"], statements=expected, bridge=False)
            audit("probe", plan, out, env)
            self.assertNotEqual(produce("(0 : Nat) = 0"), expected)
            with self.assertRaisesRegex(ValueError, "statement mismatch"):
                audit("probe", plan, out, env)
            obj.unlink()
            with self.assertRaisesRegex(ValueError, "missing module"):
                audit("probe", plan, out, env)

    def test_malformed_duties(self):
        entry = {"root": "Root", "duties": {d: "Proof." + d for d in DUTIES},
                 "assumptions": ["trusted extractor"], "open": [], "boundary": "pinned"}
        entry["statements"] = dict.fromkeys(["Root", *entry["duties"].values()], "digest")
        for duty in DUTIES:
            changed = deepcopy(entry)
            del changed["duties"][duty]
            with self.assertRaisesRegex(ValueError, "missing certificate duty"):
                closed_plan(changed)
        entry["duties"]["state"] = entry["duties"]["body"]
        with self.assertRaisesRegex(ValueError, "missing distinct"):
            closed_plan(entry)

    def test_duplicate_statement(self):
        line = 'SRBL_THEOREM_TYPE {"name":"same","type":"True"}\n'
        with self.assertRaisesRegex(ValueError, "duplicate key"):
            statements(line + line)


if __name__ == "__main__":
    unittest.main()
