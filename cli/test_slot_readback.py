"""Check typed SDK reads in returned products and after repeated writes."""
import copy
from pathlib import Path
import tempfile
import unittest

from srbl_core.execution import CheckError, run
from srbl_core.storage_effects import extract
from srbl_core.slot_model import generate


SOURCE = """
pub fn change(e: Env, n: u32) -> (u32, u32, u32) {
    let store = e.storage().persistent();
    let old = store.get::<_, u32>(&Key::Count).unwrap();
    store.set(&Key::Count, &n);
    store.set(&Key::Count, &(n + 1));
    return (old, store.get::<_, u32>(&Key::Count).unwrap(),
            e.storage().persistent().get(&Key::Other).unwrap());
}
"""


class ReadbackTests(unittest.TestCase):
    def test_order_and_signature(self):
        inv = extract(SOURCE)
        self.assertEqual(inv["status"], "supported", inv["diagnostics"])
        row = inv["endpoints"]["change"]
        self.assertEqual([x["op"] for x in row["effects"]], ["get", "set", "set", "get", "get"])
        self.assertEqual(row["effects"][-2]["result_index"], 1)
        self.assertEqual(row["result_expressions"][1], row["effects"][-2]["bind"])
        self.assertIn("r = (s.f_count, (x_n + 1), s.f_other)", generate(inv))
        self.assertIn("r.2.1 = t.f_count", generate(inv))
        self.assertIn("r = (s.f_count, (x_n + 1), s.f_other)",
                      generate(extract(SOURCE.replace("old", "__srbl_result_1"))))

    def test_reject_mismatch(self):
        for text in (SOURCE.replace("u32, u32, u32", "u32, i32, u32"),
                     SOURCE.replace("get::<_, u32>", "get::<_, i32>")):
            self.assertEqual(extract(text)["status"], "blocked")
        inv = extract(SOURCE)
        for index in (0, 2, -1, True):
            altered = copy.deepcopy(inv)
            altered["endpoints"]["change"]["effects"][-2]["result_index"] = index
            with self.assertRaises(CheckError):
                generate(altered)
        with self.assertRaises(CheckError):
            generate(extract(SOURCE.replace(".unwrap()", ".unwrap_or(0)")))

    def test_explicit_scalar(self):
        src = SOURCE.split("return (old")[0].replace("(u32, u32, u32)", "u32")
        src += "return store.get(&Key::Count).unwrap(); }"
        self.assertIn("r = t.f_count", generate(extract(src)))


if __name__ == "__main__":
    class LeanReadback(unittest.TestCase):
        def test_execution(self):
            with tempfile.TemporaryDirectory() as work:
                path = Path(work) / "Readback.lean"
                path.write_text(generate(extract(SOURCE)) + """
open SlotModel
example : invoke_change ⟨7, 12⟩ 3 = some (⟨4, 12⟩, 7, 4, 12) := rfl
example : invoke_change ⟨7, 12⟩ 4294967295 = none := rfl
#assert_module_standard_axioms
""")
                run(["lake", "env", "lean", "--root", work, path], Path(__file__).resolve().parents[1],
                    Path(work) / "readback.log", timeout=90)

    unittest.main()
