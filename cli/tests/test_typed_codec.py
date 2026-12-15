"""Portable controls for conditional conversion typing and provenance."""
import unittest

from srbl_core import typed_codec as codec
from srbl_core.execution import CheckError


def _metadata(path):
    return {"name": [{"Ident": [part, 0]} for part in path.split("::")], "is_local": True}


def _inventory():
    types = ("soroban_env_common::val::Val", "soroban_sdk::env::Env", "p::storage::Key",
             "soroban_env_common::val::ConversionError")
    meta = _metadata("p::storage")
    meta["name"].extend([{"Impl": {"Trait": 4}}, {"Ident": ["try_from_val", 0]}])
    meta["span"] = {"Untagged": {"data": dict(file_id=1, beg=dict(line=5, col=0), end=dict(line=5, col=15))}}
    params = [{"Value": [i, {"Adt": {"id": 20+i}}]} for i in range(4)] + [{"Deduplicated": 80}]
    return dict(type_decls=[dict(def_id=i+20, item_meta=_metadata(t)) for i, t in enumerate(types)],
                files=[dict(id=1, name={"Local": "src/storage.rs"})],
                trait_decls=[dict(def_id=9, item_meta=_metadata("soroban_env_common::convert::TryFromVal"))],
                trait_impls=[dict(def_id=4, impl_trait=dict(id=9, generics=dict(types=params)),
                                  methods=[dict(skip_binder=dict(id=11))])],
                fun_decls=[dict(def_id=11, item_meta=meta, body="Opaque")])


_IMPL = ("p::storage::{impl soroban_env_common::convert::TryFromVal<soroban_sdk::env::Env, "
         "p::storage::Key, soroban_env_common::val::ConversionError, !> for soroban_env_common::val::Val}")
_SITE = "Source: 'src/storage.rs', lines 5:0-5:15"
_EXTERNAL = f"""/-- [{_IMPL}::try_from_val]:
    {_SITE}
    Visibility: public -/
axiom
  Val.Insts.ForKey.try_from_val
  : soroban_sdk.env.Env → storage.Key → Result (core.result.Result soroban_env_common.val.Val
    soroban_env_common.val.ConversionError)
"""
_FUNS = f"""/-- Trait implementation: [{_IMPL}]
    {_SITE} -/
@[reducible]
def Val.Insts.ForKey :
  soroban_env_common.convert.TryFromVal soroban_env_common.val.Val soroban_sdk.env.Env storage.Key
  soroban_env_common.val.ConversionError Never := {{
  try_from_val := Val.Insts.ForKey.try_from_val
}}
"""


class TypedCodec(unittest.TestCase):
    def test_dictionary_must_match_external_signature(self):
        row, = codec._conversions(_inventory(), opaque=True)
        binding = codec._lean(row, _FUNS, _EXTERNAL)
        self.assertEqual(binding["function"], "Val.Insts.ForKey.try_from_val")
        self.assertEqual(binding["direction"], "encode")
        self.assertEqual(binding["lean_type"], "storage.Key")
        for lean, ext in ((_FUNS, _EXTERNAL.replace("storage.Key", "storage.Other")),
                          (_FUNS, _EXTERNAL.replace("5:15", "5:14")),
                          (_FUNS.replace(":= Val.Insts", ":= Other.Insts"), _EXTERNAL),
                          (_FUNS, _EXTERNAL * 2), (_FUNS * 2, _EXTERNAL)):
            with self.assertRaises(CheckError):
                codec._lean(row, lean, ext)

    def test_opposite_directions_at_same_span_are_distinct(self):
        data = _inventory()
        params = data["trait_impls"][0]["impl_trait"]["generics"]["types"]
        params[0], params[2] = params[2], params[0]
        row, = codec._conversions(data, opaque=True)
        self.assertEqual(row["direction"], "decode")
        with self.assertRaises(CheckError):
            codec._lean(row, _FUNS, _EXTERNAL)

    def test_opaque_body_never_counts_as_original(self):
        data = _inventory()
        self.assertEqual(codec._conversions(data, opaque=False), [])
        data["fun_decls"][0]["body"] = {"Structured": {}}
        self.assertEqual(codec._conversions(data, opaque=True), [])
        self.assertEqual(len(codec._conversions(data, opaque=False)), 1)

    def test_deduplicated_argument_and_wrong_trait_method(self):
        data = _inventory()
        params = data["trait_impls"][0]["impl_trait"]["generics"]["types"]
        data["elsewhere"] = params[2]
        params[2] = {"Deduplicated": 2}
        self.assertEqual(codec._conversions(data, opaque=True)[0]["rust_type"], "p::storage::Key")
        params[2] = {"Deduplicated": 0}
        with self.assertRaises(CheckError):
            codec._conversions(data, opaque=True)
        params[2] = {"Deduplicated": 2}
        data["trait_impls"][0]["methods"][0]["skip_binder"]["id"] = 4
        with self.assertRaises(CheckError):
            codec._conversions(data, opaque=True)

    def test_do_not_assume_global_bijection(self):
        self.assertIn("roundtrip : ∀ x, decode (encode x) = some x", codec.PRELUDE)
        self.assertNotIn("axiom", codec.PRELUDE)
        self.assertNotIn("sorry", codec.PRELUDE)
