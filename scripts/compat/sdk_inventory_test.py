"""Portable controls for the pinned SDK rustdoc inventory."""
import unittest
import tomllib

import sdk_inventory as sdk


def fixture():
    def item(identifier, name, visibility="public", **inner):
        return dict(id=identifier, name=name, crate_id=0, visibility=visibility, inner=inner, span=None)

    rows = [
        item(0, "soroban_sdk", module=dict(is_crate=True, items=[1, 2, 4, 8])),
        item(1, "Map", struct=dict(kind="unit")),
        item(2, "Read", trait=dict(items=[3])),
        item(3, "read", "default", function=dict(has_body=False)),
        item(4, None, use=dict(name="External", source="other::External", id=55)),
        item(5, None, "default", impl={"for": {"resolved_path": {"id": 1}},
                                     "trait": None, "is_synthetic": False,
                                     "blanket_impl": None, "items": [6, 7], "generics": {}}),
        item(6, "get", function=dict(has_body=True)),
        item(7, "internal", "default", function=dict(has_body=True)),
        item(8, "Event", enum=dict(variants=[9])),
        item(9, "Added", "default", variant=dict(kind="plain")),
    ]
    return dict(crate_version=sdk.SDK, root=0, format_version=61, includes_private=False,
                target=dict(triple=sdk.TARGET), index={str(row["id"]): row for row in rows},
                paths={"1": dict(path=["soroban_sdk", "Map"]), "2": dict(path=["soroban_sdk", "Read"])})


class InventoryTests(unittest.TestCase):
    def test_scopes_and_order(self):
        data = fixture()
        observed = sdk.inventory(data)
        self.assertEqual(observed["functions"], dict(inherent=1, trait=1))
        self.assertEqual(observed["counts"]["variant"], 1)
        self.assertEqual(observed["counts"]["use"], 1)
        self.assertEqual(observed["entries"], 7)
        self.assertTrue(all(x["correspondence"] == "open" for x in observed["items"]))
        data["index"] = dict(reversed(data["index"].items()))
        self.assertEqual(observed, sdk.inventory(data))
        data["index"]["6"]["inner"]["function"]["sig"] = {"output": "u64"}
        self.assertNotEqual(observed["api_sha256"], sdk.inventory(data)["api_sha256"])

    def test_boundaries(self):
        for update in (dict(crate_version="29.0.1"), dict(includes_private=True),
                       dict(format_version=60), dict(target=dict(triple="wasm32v1-none"))):
            with self.assertRaises(ValueError):
                sdk.inventory(dict(fixture(), **update))

    def test_lock(self):
        block = f'[[package]]\nname="soroban-sdk"\nversion="{sdk.SDK}"\nchecksum="{sdk.CHECKSUM}"\n'
        sdk.check_lock(block.encode())
        for invalid in (block * 2, block.replace(sdk.CHECKSUM, "other"), block.replace(sdk.SDK, "29.0.1")):
            with self.assertRaises(ValueError):
                sdk.check_lock(invalid.encode())

    def test_guest_target(self):
        guest = dict(fixture(), target=dict(triple=sdk.WASM))
        observed = sdk.inventory(guest, sdk.WASM, ["hazmat", "alloc", "alloc"])
        self.assertEqual(observed["target"], sdk.WASM)
        self.assertEqual(observed["features"], "alloc,hazmat")
        self.assertEqual(observed["correspondence"], "open")
        with self.assertRaises(ValueError):
            sdk.inventory(fixture(), sdk.WASM)

    def test_reject_unsupported_combinations(self):
        for target, features in ((sdk.WASM, ["testutils"]), ("wasm32-unknown-unknown", []),
                                 (sdk.TARGET, ["other"]), (sdk.TARGET, ["alloc", ""])):
            with self.assertRaises(ValueError):
                sdk.selection(target, features)

    def test_dependency_features(self):
        self.assertEqual(sdk.manifest([]), sdk.MANIFEST)
        features = sdk.selection(sdk.TARGET, ["testutils", "hazmat"])
        dep = tomllib.loads(sdk.manifest(features))["dependencies"]["soroban-sdk"]
        self.assertEqual(dep, dict(version=f"={sdk.SDK}", features=["hazmat", "testutils"]))
        tree = f"soroban-sdk v{sdk.SDK} "
        self.assertEqual(sdk.resolved_features(tree, []), [])
        closure = ["hazmat", "hazmat-address", "hazmat-crypto", "testutils"]
        self.assertEqual(sdk.resolved_features(tree + ",".join(closure), features), closure)
        for bad in (tree, tree + "hazmat,testutils", tree + "unknown", tree + "docs\nother"):
            with self.assertRaises(ValueError):
                sdk.resolved_features(bad, features)


if __name__ == "__main__":
    unittest.main()
