"""Portable controls plus an optional Lean run for generated slot transitions."""
from pathlib import Path
import tempfile
import unittest

from srbl_core.execution import CheckError, run
from srbl_core.lean import statement_hashes, theorem_commands
from srbl_core.slot_model import generate, theorems
from srbl_core.storage_effects import extract


ROOT = Path(__file__).resolve().parents[1]
SOURCE = (ROOT / "tests/workflow/slots.rs").read_text()
REPEATED = """
impl Example {
    pub fn update(env: Env, x: u128, y: u128) {
        let store = env.storage().instance();
        let first = x.checked_add(y).unwrap();
        store.set(&Key::Value, &first);
        let current: u128 = store.get(&Key::Value).unwrap();
        store.set(&Key::Value, &(current - y));
    }
}
"""


class SlotTests(unittest.TestCase):
    def test_widths_and_frames(self):
        effects = extract(SOURCE)
        model = generate(effects)
        self.assertIn("s.f_lower < 4294967296 ∧ s.f_upper < 18446744073709551616", model)
        self.assertIn("x_amount ≤ s.f_lower", model)
        self.assertIn("(s.f_upper + x_amount) < 18446744073709551616", model)
        self.assertEqual(theorems(effects), [
            "SlotModel.step___constructor_typed",
            "SlotModel.step_decrease_typed",
            "SlotModel.step_decrease_frame_upper",
            "SlotModel.step_increase_typed",
            "SlotModel.step_increase_frame_lower",
        ])

    def test_order_and_intermediate_overflow(self):
        model = generate(extract(REPEATED))
        self.assertIn(f"(x_x + x_y) < {2**128}", model)
        self.assertIn("some ⟨((x_x + x_y) - x_y)⟩", model)

    def test_mixed_durability(self):
        src = SOURCE.replace("store.set(&Slot::Upper", "env.storage().temporary().set(&Slot::Upper")
        src = src.replace("store.get(&Slot::Upper", "env.storage().temporary().get(&Slot::Upper")
        effects = extract(src)
        self.assertEqual(effects["fields"]["upper"]["storage"], "temporary")
        self.assertIn("step_decrease_frame_upper", generate(effects))

    def test_decline(self):
        for before, after in (("checked_add", "wrapping_add"), ("checked_sub", "checked_mul"),
                              ("amount: u32", "amount: u64"), ("u64", "i64"),
                              ("get(&Slot::Lower).unwrap()", "get(&Slot::Lower).unwrap_or(0)"),
                              ("set(&Slot::Lower, &next)", "remove(&Slot::Lower)")):
            with self.subTest(after=after), self.assertRaises(CheckError):
                generate(extract(SOURCE.replace(before, after)))

    def test_missing_and_modified_effects(self):
        for change in (dict(writes=[]), dict(reads=[]), dict(output="u32")):
            effects = extract(SOURCE)
            effects["endpoints"]["decrease"].update(change)
            with self.assertRaises(CheckError):
                generate(effects)
        for value in ("unknown", "lower+upper", "by sorry", "4294967296u32", "next+1u64"):
            effects = extract(SOURCE)
            effects["endpoints"]["decrease"]["effects"][-1]["value"] = value
            with self.assertRaises(CheckError):
                generate(effects)


if __name__ == "__main__":
    class LeanTests(unittest.TestCase):
        def test_transitions(self):
            cases = [(SOURCE, """
open SlotModel
example : step___constructor ⟨12, 14⟩ = some ⟨10, 20⟩ := rfl
example : step_decrease ⟨10, 20⟩ 10 = some ⟨0, 20⟩ := rfl
example : step_decrease ⟨10, 20⟩ 11 = none := rfl
example : step_increase ⟨10, 20⟩ 1 = some ⟨10, 21⟩ := rfl
example : step_increase ⟨10, 18446744073709551615⟩ 1 = none := rfl
"""), (REPEATED, """
open SlotModel
example : step_update ⟨7⟩ 3 2 = some ⟨3⟩ := rfl
example : step_update ⟨7⟩ 340282366920938463463374607431768211455 1 = none := rfl
""")]
            for source, examples in cases:
                effects = extract(source)
                names = theorems(effects)
                with tempfile.TemporaryDirectory() as work:
                    out = Path(work)
                    lean = out / "Slots.lean"
                    lean.write_text(generate(effects) + examples + theorem_commands(names, True)
                                    + "\n#assert_module_standard_axioms\n")
                    log = out / "lean.log"
                    run(["lake", "env", "lean", "--root", out, lean], ROOT, log, timeout=60)
                    self.assertEqual(set(statement_hashes(log, names)), set(names))

    unittest.main()
