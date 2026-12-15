"""Compatibility controls for theorem reuse across contracts and toolchains."""

import copy
import unittest

from srbl_core.execution import CheckError
from srbl_core.theorem_dependencies import changes, fingerprint, invalidate, profile


def build(**overrides):
    base = dict(rust_sha256="1" * 64, sdk_version="30.0.0", host_version="30.0.1",
                compiler_version="rustc 1.99.0", features=["sdk/alloc", "contract/test"],
                target="wasm32v1-none", expansion_sha256="2" * 64, lean_toolchain="leanprover/lean4:v4.29.0")
    return profile(**{**base, **overrides})


def theorem(*dependencies):
    return dict(profile=build(), statement_sha256="3" * 64, proof_sha256="4" * 64,
                assumptions=["ordered keys", "live entries"], dependencies=list(dependencies))


def snapshot():
    return {
        "Codec": theorem(),
        "Account.read": theorem("Codec"),
        "Account.write": theorem("Codec"),
        "Storage.history": theorem("Account.read", "Account.write"),
        "Unrelated": theorem(),
    }


class TheoremDependencies(unittest.TestCase):
    def test_feature_order_and_snapshot_order_do_not_matter(self):
        before = snapshot()
        after = copy.deepcopy(before)
        for row in after.values():
            row["profile"]["features"] = ["sdk/alloc", "sdk/alloc", "contract/test"]
            row["assumptions"].reverse()
            row["dependencies"].reverse()
        original = copy.deepcopy(after)
        self.assertEqual(changes(build(), after["Codec"]["profile"]), [])
        self.assertEqual(fingerprint(build()), fingerprint(after["Codec"]["profile"]))
        self.assertEqual(invalidate(before, after), {})
        self.assertEqual(original, after)

    def test_profile_changes_invalidate_only_dependents(self):
        before = snapshot()
        for field, value in dict(rust_sha256="a" * 64, sdk_version="30.0.1", host_version="30.0.2",
                                 compiler_version="rustc 1.99.1", features=[], target="x86_64-unknown-linux-gnu",
                                 expansion_sha256="b" * 64, lean_toolchain="leanprover/lean4:v4.30.0").items():
            with self.subTest(field=field):
                current = build(**{field: value})
                self.assertNotEqual(fingerprint(build()), fingerprint(current))
                self.assertEqual(changes(build(), current), [field])
                after = snapshot()
                after["Codec"]["profile"] = current
                self.assertEqual(invalidate(before, after), {
                    "Codec": ["profile." + field],
                    "Account.read": ["invalid dependency: Codec"],
                    "Account.write": ["invalid dependency: Codec"],
                    "Storage.history": ["invalid dependency: Account.read", "invalid dependency: Account.write"],
                })

    def test_statement_assumptions_body_and_supporting_evidence_are_bound(self):
        before = snapshot()
        for field, value in dict(statement_sha256="5" * 64, proof_sha256="6" * 64,
                                 assumptions=["ordered keys"], dependencies=[], correspondence={"host": "open"}).items():
            with self.subTest(field=field):
                after = snapshot()
                after["Account.write"][field] = value
                self.assertEqual(invalidate(before, after), {
                    "Account.write": [field], "Storage.history": ["invalid dependency: Account.write"]})
        after = snapshot()
        before["Codec"]["extra"] = True
        after["Codec"]["extra"] = 1
        self.assertIn("extra", invalidate(before, after)["Codec"])

    def test_added_removed_and_unresolved(self):
        complete = snapshot()
        self.assertEqual(set(invalidate({}, complete)), set(complete))
        partial = snapshot()
        del partial["Codec"]
        invalid = invalidate(complete, partial)
        self.assertEqual(invalid.pop("Codec"), ["removed"])
        self.assertEqual(invalid, invalidate(partial, partial))
        self.assertEqual(invalid["Account.read"], ["missing dependency: Codec"])
        self.assertIn("Storage.history", invalid)
        self.assertEqual(set(invalidate(partial, complete)), set(complete) - {"Unrelated"})

    def test_cyclic_components_and_dependents_cannot_be_reused(self):
        rows = snapshot()
        rows["Codec"]["dependencies"] = ["Account.write"]
        rows["Other loop"] = theorem("Other loop")
        issues = invalidate(rows, rows)
        self.assertEqual(set(issues), set(rows) - {"Unrelated"})
        self.assertTrue(all("cycle" in reasons[0] for reasons in issues.values()))

    def test_all_three_node_graphs_against_reachability(self):
        # A node needs rechecking iff it reaches either the changed statement
        # (A) or a cycle. Include every combination of self and cross edges.
        ids = "ABC"
        for mask in range(1 << 9):
            graph = {name: {dep for j, dep in enumerate(ids) if mask & (1 << (3 * i + j))}
                     for i, name in enumerate(ids)}
            rows = {name: theorem(*sorted(deps)) for name, deps in graph.items()}
            after = {**rows, "A": dict(rows["A"], statement_sha256="7" * 64)}
            for mid in ids:
                for src in ids:
                    if mid in graph[src]:
                        graph[src].update(graph[mid])
            cyclic = {name for name in ids if name in graph[name]}
            expected = {"A"} | {name for name, reached in graph.items() if reached & (cyclic | {"A"})}
            self.assertEqual(set(invalidate(rows, after)), expected, mask)

    def test_invalid_profiles_and_records_fail_closed(self):
        for fields in ({"new_key": 3}, {"rust_sha256": "short"}, {"expansion_sha256": "z" * 64},
                       {"compiler_version": "unknown"}, {"features": "alloc"}, {"features": [True]},
                       {"sdk_version": ""}, {"host_version": None}, {"lean_toolchain": []}):
            with self.subTest(fields=fields), self.assertRaises(CheckError):
                build(**fields)
        for overrides in ({"profile": None}, {"profile": {}}, {"assumptions": None}, {"dependencies": [""]},
                          {"dependencies": ["d", "d"]}, {"statement_sha256": 42}, {"proof_sha256": None},
                          {"extra": float("nan")}):
            with self.subTest(fields=overrides), self.assertRaises(CheckError):
                invalidate({}, {"t": {**theorem(), **overrides}})
        for malformed in (None, [], {"": theorem()}, {"bad": []}):
            with self.subTest(rows=malformed), self.assertRaises(CheckError):
                invalidate(malformed, {})

    def test_deep_dependencies_do_not_rely_on_python_recursion(self):
        before = {"0": theorem(), **{str(i): theorem(str(i - 1)) for i in range(1, 1200)}}
        after = {**before, "0": dict(theorem(), assumptions=[])}
        self.assertEqual(set(invalidate(before, after)), set(before))


if __name__ == "__main__":
    unittest.main()
