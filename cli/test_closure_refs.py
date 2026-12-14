"""Root references follow closure bodies only, never other items Charon nests under a function."""
import unittest

from srbl_core import extraction


def decl(ident, parts, body=True, local=True):
    return dict(def_id=ident, item_meta=dict(name=parts, is_local=local),
                body=dict(Structured=[]) if body else "Opaque")


class ClosureRefs(unittest.TestCase):
    def test_only_closure_bodies_are_followed(self):
        root = [{"Ident": ["p", 0]}, {"Impl": {"Ty": {}}}, {"Ident": ["redeem", 0]}]
        decls = [decl(0, root),
                 decl(1, root + [{"Impl": {"Trait": 3}}, {"Ident": ["call_mut", 0]}]),
                 decl(2, root + [{"Builtin": {}}]),
                 decl(3, root + [{"Ident": ["SYMBOL", 0]}])]
        functions = {d["def_id"]: dict(local=True) for d in decls}
        extraction._references(dict(fun_decls=decls), functions)
        self.assertEqual(functions[0]["closures"], [1])
        self.assertTrue(extraction._closure_body(decls[1], len(root)))
        self.assertFalse(extraction._closure_body(decls[2], len(root)))
        self.assertFalse(extraction._closure_body(decls[3], len(root)))


if __name__ == "__main__":
    unittest.main()
