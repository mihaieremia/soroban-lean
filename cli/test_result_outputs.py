"""Result<T, E> endpoint outputs: the Ok path is extracted, everything else fails closed."""
import unittest

from srbl_core import storage_effects, storage_helpers
from srbl_core.storage_helpers import _tokens, result_success_path
from test_storage_value_types import analyze

U32 = dict(name="threshold", type="u32")
VOID_ERROR = [{"result": {"ok_type": "void", "error_type": "error"}}]
U32_UDT = [{"result": {"ok_type": "u32", "error_type": {"udt": {"name": "Fault"}}}}]

SETTER = """
    pub fn set_threshold(env: Env, threshold: u32) -> Result<(), Error> {
        if threshold == 0 {
            return Err(Error::InvalidThreshold);
        }
        env.storage().instance().set(&DataKey::Hash, &threshold);
        Ok(())
    }"""

GETTER = """
    pub fn threshold(env: Env) -> Result<u32, Fault> {
        let v: u32 = env.storage().instance().get(&DataKey::Hash).unwrap_or(0);
        Ok(v)
    }"""


def body(text):
    return list(_tokens(text))


class SuccessPath(unittest.TestCase):
    def test_guard_and_unit_tail(self):
        out = result_success_path(body("if t == 0 { return Err(E::X); } store(t); Ok(())"))
        self.assertEqual(out, body("assert!(!(t == 0)); store(t);"))

    def test_value_tail_and_final_return(self):
        self.assertEqual(result_success_path(body("let v = read(); Ok(v)")), body("let v = read(); v"))
        self.assertEqual(result_success_path(body("let v = read(); return Ok(v);")), body("let v = read(); v"))

    def test_outside_the_subset_fails_closed(self):
        cases = [
            ("`?` on a Result", "let v = read()?; Ok(v)"),
            ("Err or Ok outside", "if t == 0 { return Err(E::X); } else { store(t); } Ok(())"),
            ("Err or Ok outside", "if t == 0 { return Ok(()); } store(t); Ok(())"),
            ("Err or Ok outside", "let Some(v) = find(t) else { return Err(E::X); }; Ok(v)"),
            ("must end in Ok", "store(t); Err(E::X)"),
            ("must end in Ok", "store(t); t"),
            ("inside the Ok value", "Ok(Ok(t))"),
        ]
        for reason, text in cases:
            with self.subTest(text):
                with self.assertRaisesRegex(storage_helpers._Unsupported, reason):
                    result_success_path(body(text))


class Drafts(unittest.TestCase):
    def test_setter_is_drafted_with_the_ok_path_assumption(self):
        rows, detail = analyze(SETTER, "set_threshold", [U32], VOID_ERROR)
        self.assertEqual(detail["status"], "drafted", detail)
        self.assertTrue(rows)
        self.assertTrue(all(any("returns Result<T, E>" in a for a in r["assumptions"]) for r in rows))

    def test_getter_value_and_named_error_match_the_abi(self):
        _, detail = analyze(GETTER, "threshold", [], U32_UDT)
        self.assertNotEqual(detail["status"], "unsupported_effects", detail)
        self.assertFalse(any("Result" in d for d in detail.get("diagnostics", [])), detail)

    def test_abi_mismatches_fail_closed(self):
        for outputs in (["void"], [], [{"result": {"ok_type": "u64", "error_type": "error"}}],
                        [{"result": {"ok_type": "void", "error_type": {"udt": {"name": "Other"}}}}]):
            with self.subTest(outputs):
                _, detail = analyze(SETTER, "set_threshold", [U32], outputs)
                self.assertNotEqual(detail["status"], "drafted", detail)


class AbiShape(unittest.TestCase):
    def test_builtin_error_only_for_a_type_named_error(self):
        row = dict(output=None, error_type="Error")
        self.assertTrue(storage_effects.matches_output(row, VOID_ERROR))
        self.assertTrue(storage_effects.matches_output(
            row, [{"result": {"ok_type": "void", "error_type": {"udt": {"name": "Error"}}}}]))
        self.assertFalse(storage_effects.matches_output(dict(row, error_type="Fault"), VOID_ERROR))
        self.assertTrue(storage_effects.matches_output(dict(output="u32", error_type="Fault"), U32_UDT))
        self.assertFalse(storage_effects.matches_output(dict(output="u32", error_type="Fault"), ["u32"]))
        # Without an error type a Result ABI is never a bare match.
        self.assertFalse(storage_effects.matches_output(dict(output=None), VOID_ERROR))


if __name__ == "__main__":
    unittest.main()
