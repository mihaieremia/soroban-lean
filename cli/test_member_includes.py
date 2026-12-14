"""Controls for including workspace-member dependency crates in native extraction."""
import ast
import inspect
import textwrap
import unittest
from unittest.mock import patch

from srbl_core import scan


def package(name, deps=(), kinds=("lib",), member=True, pid=None):
    return dict(id=pid or name, name=name, dependencies=list(deps),
                targets=[dict(name=name, kind=list(kinds))])


class MemberIncludes(unittest.TestCase):
    def test_member_dependency_crates(self):
        pool = package("pool", [
            dict(name="common", kind=None, path="/ws/common"),
            dict(name="pool-interface", kind=None, path="/ws/interfaces/pool"),
            dict(name="test-utils", kind="dev", path="/ws/test-utils"),
            dict(name="soroban-sdk", kind=None),
            dict(name="outside", kind=None, path="/elsewhere/outside"),
        ], kinds=("cdylib", "rlib"))
        metadata = dict(packages=[pool, package("common"), package("pool-interface"), package("test-utils"),
                                  package("outside")],
                        workspace_members=["pool", "common", "pool-interface", "test-utils"])
        self.assertEqual(scan.member_dependency_crates(metadata, pool), ["common", "pool_interface"])
        self.assertEqual(scan.member_dependency_crates(metadata, package("lonely")), [])

    def test_retries_replay_included_crates(self):
        failed = dict(flags=dict(charon=["cargo", "--start-from", "p::f", "--include", "common",
                                         "--opaque", "p::g", "--include", "pool_interface", "--", "--locked"]))
        self.assertEqual(scan._replay(failed), dict(start_from=["p::f"], opaque=["p::g"],
                                                    includes=["common", "pool_interface"]))
        with patch.object(scan, "scan_extract", return_value=(dict(status="failed", stages=[]), [])) as extract:
            scan._retry_codec(dict(attempts=[]), dict(name="f"), [], "/ws", "/out", 10, ["--locked"],
                              "p::f", ["p::g"], None, includes=["common"])
        self.assertEqual(extract.call_args.kwargs["includes"], ["common"])


    def test_scan_report_members_is_not_shadowed(self):
        # scan_workspace writes `members` (a dict of workspace members) into the
        # report. A per-package list bound to the same name broke hybrid's
        # `scan["members"].items()` after every scan.
        tree = ast.parse(textwrap.dedent(inspect.getsource(scan.scan_workspace)))
        bound = [n for n in ast.walk(tree) if isinstance(n, ast.Name) and n.id == "members"
                 and isinstance(n.ctx, ast.Store)]
        self.assertEqual(len(bound), 1)


if __name__ == "__main__":
    unittest.main()
