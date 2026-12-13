"""Portable controls for finite execution evidence."""
from pathlib import Path
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import production_observations as obs


class Observations(unittest.TestCase):
    def run_cases(self, output, expr="min"):
        with patch.object(obs, "VALUES", (0, 1)), patch.object(obs, "digest", return_value="pin"), \
             patch.object(obs.subprocess, "run", side_effect=output):
            return obs.observe(Path("/target/debug/host"), "a.wasm",
                               obs.formula.expression([expr, "x", "y"]),
                               dict(endpoint="p::cap", wasm="abc"))

    @staticmethod
    def invoke(args, **kwargs):
        a, b = args[2:4]
        return SimpleNamespace(returncode=0, stdout=f"30.0.1 30 abc {a} {b} 00000003{min(int(a),int(b)):08x} 3 4")

    def test_exact_xdr_and_subject(self):
        report = self.run_cases(self.invoke)
        self.assertEqual(report["status"], "matched_samples")
        self.assertEqual(report["universal_correspondence"], "open")
        self.assertEqual(len(report["samples"]), 4)
        self.assertEqual(self.run_cases(self.invoke, "max")["status"], "incomplete")

        def altered(*args, **kwargs):
            result = self.invoke(*args, **kwargs)
            result.stdout = result.stdout.replace("abc", "xyz")
            return result
        with self.assertRaises(obs.CheckError):
            self.run_cases(altered)

    def test_typed_traps_distinguish_host_class_from_runner_failure(self):
        names = ("x", "y")
        rule = dict(requires=[{"eq": [{"arg": "y"}, 0]}], fails="divisionByZero")
        abi = dict(inputs=[dict(name=k, type="u32") for k in names], outputs=["u32"])
        subject = obs.Typed(rule, names, obs.typed_rule.compile_parts(rule, abi))

        def probe(args, **kwargs):
            return SimpleNamespace(returncode=0, stdout=f"30.0.1 30 abc {args[2]} {args[3]} WasmVm.InvalidAction 1 2")

        with patch.object(obs, "VALUES", (0, 1)), patch.object(obs, "digest", return_value="pin"), \
                patch.object(obs.subprocess, "run", side_effect=probe) as invoke:
            args = Path("/target/debug/host"), "a.wasm", subject, dict(endpoint="p::div", wasm="abc")
            report = obs.observe(*args)
            self.assertEqual(report["status"], "matched_samples")
            self.assertEqual(report["out_of_domain"], [[0, 1], [1, 1]])
            self.assertEqual(report["samples"][0]["observation_scope"], "host_error_class_only")
            invoke.side_effect = lambda *a, **k: SimpleNamespace(returncode=1, stderr="WasmVm.InvalidAction")
            self.assertEqual(obs.observe(*args)["status"], "incomplete")
            invoke.side_effect = self.invoke
            self.assertEqual(obs.observe(*args)["status"], "incomplete")
        self.assertEqual(self.run_cases(probe)["status"], "incomplete")

    def test_failed_calls_and_domain_exclusions_remain_visible(self):
        report = self.run_cases(lambda *a, **k: SimpleNamespace(returncode=1, stderr="trap"), "sub")
        self.assertEqual(report["status"], "incomplete")
        self.assertEqual(report["out_of_domain"], [[0, 1]])
        self.assertEqual(len(report["samples"]), 3)
        self.assertEqual({s["status"] for s in report["samples"]}, {"execution_failed"})


if __name__ == "__main__":
    unittest.main()
