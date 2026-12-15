"""Portable controls for resource-aware proof scheduling."""
from argparse import Namespace
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core.parallelism import _limits, proof_jobs


class ProofJobs(unittest.TestCase):
    def test_explicit_and_ordered(self):
        for kwargs in (dict(mode="hybrid"), dict(mode="assisted"), dict(provider="recorded"),
                       dict(knowledge="index")):
            with patch("srbl_core.parallelism._limits", return_value=4):
                self.assertEqual(proof_jobs(Namespace(jobs=None, **kwargs)), 1)
                self.assertEqual(proof_jobs(Namespace(jobs=3, **kwargs)), 3)

    def test_affinity_and_headroom(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for cpu, gib, expected in ((24, 64, 8), (6, 32, 3), (16, 12, 2), (1, 1, 1)):
                self.assertEqual(_limits(cpu, gib << 30, root, root), expected)

    def test_parent_cpu_and_child_memory(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            group = root / "child"
            group.mkdir()
            (root / "cpu.max").write_text("600000 100000")
            (group / "cpu.max").write_text("max 100000")
            self.assertEqual(_limits(24, 64 << 30, group, root), 3)
            (group / "memory.max").write_text(str(16 << 30))
            (group / "memory.current").write_text(str(4 << 30))
            self.assertEqual(_limits(24, 64 << 30, group, root), 2)

    def test_unavailable_limits(self):
        with patch("os.sched_getaffinity", create=True, side_effect=OSError):
            self.assertEqual(proof_jobs(Namespace(jobs=None)), 1)
