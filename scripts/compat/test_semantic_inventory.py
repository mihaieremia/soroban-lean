"""Portable controls for the SDK/host compiler inventory."""
from collections import Counter
import json
import os
from pathlib import Path
import tempfile
import unittest

import semantic_inventory as runner
import semantic_summary as summary
import guest_inventory
from srbl_core.execution import CheckError, digest, write_json


class Discovery(unittest.TestCase):
    @unittest.skipUnless(os.environ.get("SRBL_SEMANTIC_REPORT"), "requires full SDK matrix")
    def test_full_snapshot(self):
        root = Path(os.environ["SRBL_SEMANTIC_REPORT"])
        report = json.loads((root / "summary.json").read_bytes())
        self.assertEqual(report["correspondence"], "open")
        for path, sha in report["sha256"].items():
            self.assertEqual(digest(root / path), sha)
        matrix = json.loads((root / "matrix.json").read_bytes())
        expected = runner.matrix(sorted(runner.rustdoc.FEATURES))
        self.assertEqual(set(matrix), set(expected))
        totals = Counter()
        for name, row in matrix.items():
            self.assertEqual(row["status"], "indexed")
            self.assertTrue(all(row[k] == v for k, v in expected[name].items()))
            path = root / row["file"]
            self.assertEqual(digest(path), row["sha256"])
            data = json.loads(path.read_bytes())
            self.assertEqual(data["pins"]["target"], row["target"])
            self.assertEqual(data["pins"]["features"], row["features"])
            self.assertEqual(len(data["symbols"]), row["entries"])
            self.assertEqual(sum(r["kind"] == "function" for r in data["symbols"]), row["functions"])
            matches = [r["bodies"][0] for r in data["symbols"] if r["disposition"] == "candidate"]
            self.assertEqual(len(matches), len(set(matches)))
            self.assertTrue(set(matches).issubset(data["nodes"]))
            self.assertTrue(all(r["host_correspondence"] == r["source_correspondence"] == "open"
                                for r in data["symbols"]))
            totals.update(r["disposition"] for r in data["symbols"])
        self.assertEqual(dict(totals), report["observations"])
        self.assertEqual(totals["unresolved"] + totals["ambiguous"], 0)
        self.assertGreater(totals["requires_implementation"], 0)
        guest = json.loads((root / "guest.json").read_bytes())
        host = json.loads((root / "host.json").read_bytes())
        self.assertEqual(len(host["imports"]), 200)
        self.assertEqual({i["name"] for i in host["imports"]}, {i["name"] for i in guest["imports"]})
        self.assertTrue(all(i["matched_extern_name"] for i in guest["imports"]))
        self.assertTrue(all(i["root"] and len(i["dispatch"]) == 1 and i["host_correspondence"] == "open"
                            for i in host["imports"]))
        self.assertEqual(report["found_host_models"], 200)

    def test_feature_matrix_and_anchor_counts(self):
        rows = runner.matrix(sorted(runner.rustdoc.FEATURES))
        self.assertEqual(len(rows), 60)
        self.assertEqual(sum(len(x["requested"]) for x in rows.values()), 96)
        self.assertEqual({runner._anchors(x) for x in rows.values()}, {None, "host", "host_all", "guest", "guest_all"})
        for config in rows.values():
            if "hazmat" in config["features"]:
                self.assertTrue({"hazmat-crypto", "hazmat-address"} <= set(config["features"]))
            if config["target"] == "wasm32v1-none":
                self.assertNotIn("testutils", config["features"])
        with self.assertRaises(CheckError):
            runner.matrix(sorted(runner.rustdoc.FEATURES | {"other"}))

    def test_forwarders_are_not_independent_usage(self):
        def guest(name, target):
            return ("soroban_env_guest[ab]::guest::{impl#5}::" + name, dict(
                calls=["soroban_env_guest[ab]::guest::map::{extern#0}::" + target],
                direct_host_dependencies=[]))
        methods = dict([guest("map_put", "map_put"), guest("map_del", "wrong")])
        imports = {"map_put": "m.1", "map_del": "m.2"}
        sdk = {"soroban_sdk[ab]::env::{impl#11}::" + k: dict(direct_host_dependencies=[k]) for k in imports}
        result = guest_inventory.edges(methods, imports, sdk)
        self.assertEqual(result["matching_forwarders"], 1)
        self.assertEqual(result["sdk_or_environment_uses"], 0)
        sdk["soroban_sdk[ab]::map::{impl#3}::set"] = dict(direct_host_dependencies=["map_put"])
        result = guest_inventory.edges(methods, imports, sdk)
        self.assertEqual(result["sdk_or_environment_uses"], 1)
        self.assertTrue(all(row["correspondence"] == "open" for row in result["imports"]))

    def test_observation_denominator_and_join(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            artifact = folder / "sdk.json"
            symbol = dict(symbol="soroban_sdk::map::Map::set", kind="function", sha256="abc",
                          disposition="candidate", host_dependencies=["map_put"])
            typed = dict(pins=dict(host_catalog_sha256="catalog"), symbols=[symbol])
            write_json(artifact, typed)
            tested = dict(file="sdk.json", status="indexed", sha256=digest(artifact))
            configs = dict(native=tested, wasm=tested, missing=dict(status="open"))
            host = dict(host_catalog_sha256="catalog",
                        imports=[dict(import_id="m.1", name="map_put", lean_model="Host.missing")])
            lean = dict(declarations={"SorobanLean.SDK.Map.set": dict(kind="definition")})
            joined = summary.join(folder, configs, host, lean)
            self.assertEqual(joined["observations"], {"candidate": 2})
            self.assertEqual(joined["distinct_declaration_fingerprints"], 1)
            self.assertEqual(joined["declaration_fingerprints_with_lean_name_candidate"], 1)
            self.assertEqual(joined["found_host_models"], 0)
            self.assertEqual(joined["models"]["m.1"]["correspondence"], "open")
            with self.assertRaises(CheckError):
                summary.join(folder, configs, dict(host, host_catalog_sha256="stale"), lean)
            write_json(artifact, dict(typed, symbols=[]))
            with self.assertRaises(CheckError):
                summary.join(folder, configs, host, lean)


if __name__ == "__main__":
    unittest.main()
