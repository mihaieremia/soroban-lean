import unittest
from copy import deepcopy

from srbl_core.execution import CheckError
from srbl_core.sdk_inventory import _pin
from srbl_core.sdk_links import links, validate


class CandidateLinks(unittest.TestCase):
    def setUp(self):
        self.source = dict(sdk_version="30.0.0", source_sha256="sdk", host_catalog_sha256="catalog",
                           symbols=[dict(kind="fn", symbol="soroban_sdk::Map::get", file="sdk/src/map.rs",
                                         line=360, sha256="fn")])
        self.graph = dict(nodes=[dict(id=4, path="soroban_sdk::map::get", name="get", line=360,
                                      file="/cargo/soroban-sdk-30.0.0/src/map.rs")])
        self.index = dict(sdk_version="30.0.0", schema="srbl-sdk-compiler-v1",
                          nodes={"get": dict(sha256="body")}, symbols=[
                              dict(kind="function", symbol="soroban_sdk::map::Map::get", bodies=["get"],
                                   disposition="candidate", host_dependencies=["map_has", "map_get"])])
        self.index["pins"] = dict(schema=self.index["schema"], source_sha256="sdk",
                                  graph_sha256=_pin(self.index["nodes"]), registry_sha256=_pin(self.index["symbols"]),
                                  host_catalog_sha256="catalog", target="wasm32v1-none", features=[])
        self.index["identity"] = _pin(self.index["pins"])

    def rows(self):
        return links(self.graph, self.source, self.index, [dict(name="map_get", symbol="m.1")],
                     [dict(name="map_get", import_id="m.1", root="host.rs", lean_model="model")])

    def test_exact_candidates_keep_unobserved_dependencies(self):
        validate(self.index, self.source, "wasm32v1-none", [])
        row, = self.rows()
        self.assertEqual(row["status"], "typed_candidate")
        self.assertEqual(row["correspondence"], "open")
        self.assertEqual([x["module_import"] for x in row["host"]], [None, "m.1"])
        self.assertEqual(row["host"][1]["roots"][0]["model"], "model")
        self.index["symbols"] *= 2
        self.assertEqual(self.rows()[0]["status"], "source_candidate")
        self.graph["nodes"][0]["line"] += 1
        self.assertEqual(self.rows()[0]["status"], "unresolved")

    def test_invalidate_configuration_or_source_drift(self):
        for target, features in [("native", []), ("wasm32v1-none", ["alloc"])]:
            with self.assertRaises(CheckError):
                validate(self.index, self.source, target, features)
        for key in ["host_catalog_sha256", "source_sha256", "sdk_version"]:
            with self.assertRaises(CheckError):
                validate(self.index, dict(self.source, **{key: "changed"}), "wasm32v1-none", [])
        for field in ("symbols", "nodes"):
            changed = deepcopy(self.index)
            changed[field].clear()
            with self.assertRaises(CheckError):
                validate(changed, self.source, "wasm32v1-none", [])

    def test_distinguish_implementations_by_source_location(self):
        node = self.index["nodes"]["get"]
        node["location"] = dict(file="src/map.rs", start=[360, 4])
        self.index["nodes"]["other::get"] = dict(sha256="other",
            location=dict(file="src/map.rs", start=[421, 4]))
        self.index["symbols"].append(dict(self.index["symbols"][0], bodies=["other::get"]))
        self.assertEqual(self.rows()[0]["body"], "get")
        self.index["nodes"]["other::get"]["location"]["start"][0] = 360
        self.assertEqual(self.rows()[0]["status"], "source_candidate")

    def test_declaration_is_not_a_method(self):
        self.source["symbols"][0]["kind"] = "struct"
        row, = self.rows()
        self.assertEqual(row["kind"], "struct")
        self.assertEqual(row["status"], "source_candidate")
        self.assertNotIn("host", row)

    def test_forwarders_do_not_count_as_calls(self):
        body = "soroban_sdk[4c01]::env::{impl#11}::map_get"
        self.index["nodes"][body] = dict(location=dict(file="src/env.rs"), direct_host_dependencies=["map_get"],
                                         calls=["soroban_env_common[aa90]::env::Env::map_get"], sha256="b")
        self.graph["nodes"][0].update(path="soroban_sdk::env::map_get", name="map_get",
                                      file="/cargo/soroban-sdk-30.0.0/src/env.rs")
        self.assertEqual(self.rows()[0]["status"], "forwarder_candidate")
        self.assertNotIn("host", self.rows()[0])
        self.index["nodes"][body]["calls"] = []
        self.assertEqual(self.rows()[0]["status"], "unresolved")


if __name__ == "__main__":
    unittest.main()
