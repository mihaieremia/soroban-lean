"""Tests for uniform axiom-free Aeneas Lean elaboration (`aeneas_module.py`)."""

from hashlib import sha256
import json
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

from srbl_core import aeneas_module as am
from srbl_core.execution import CheckError

REPO = Path(__file__).resolve().parents[2]


def _write_module(
    directory: Path,
    *,
    ns: str,
    types_ext: str = "axiom ExtEnv : Type\naxiom ExtMap (K V : Type _) : Type _\n",
    types_body: str = "",
    funs_ext: str = "open Aeneas\naxiom host_storage_get (e : ExtEnv) : Result Std.U32\n",
    funs_body: str = "",
):
    directory.mkdir(parents=True, exist_ok=True)
    if not types_body:
        types_body = f"namespace {ns}\ninductive Key where | Fee : Key\nend {ns}\n"
    if not funs_body:
        funs_body = (
            f"namespace {ns}\n"
            f"def get_fee (e : ExtEnv) : Result Std.U32 := host_storage_get e\n"
            f"def add_one (x : Std.U32) : Result Std.U32 := x + 1#u32\n"
            f"end {ns}\n"
        )
    (directory / "TypesExternal_Template.lean").write_text(types_ext)
    (directory / "Types.lean").write_text(types_body)
    (directory / "FunsExternal_Template.lean").write_text(funs_ext)
    (directory / "Funs.lean").write_text(funs_body)


def _primed_lean_ready() -> bool:
    return (
        shutil.which("lake") is not None
        and (REPO / ".lake/build/lib/lean/SorobanLean/ProofAudit.olean").is_file()
        and (REPO / "aeneas-bridge/.lake/packages/aeneas/backends/lean/.lake/build/lib/lean/Aeneas.olean").is_file()
    )


class ElaborationTest(unittest.TestCase):
    def test_elaborate_single_eliminates_all_axioms_and_classifies_ops(self):
        with tempfile.TemporaryDirectory() as tmp:
            mod_dir = Path(tmp) / "EndpointScan"
            _write_module(
                mod_dir,
                ns="fee_vault",
                funs_ext=(
                    "open Aeneas\n"
                    "axiom host_storage_get (e : ExtEnv) : Result Std.U32\n"
                    "axiom require_auth (e : ExtEnv) : Result Unit\n"
                    "axiom checked_mul_u32 (a b : Std.U32) : Result Std.U32\n"
                    "axiom try_invoke_contract (e : ExtEnv) : Result Std.U32\n"
                    "axiom misc_helper (x : Std.U32) : Result Std.U32\n"
                ),
            )
            elab = am.elaborate_single(mod_dir, crate_ns="fee_vault")
            self.assertEqual(elab.sdk_class(), "FeeVaultSDK")
            self.assertEqual(elab.binder_header(), "[host : FeeVaultSDK]")
            self.assertNotIn("axiom ", elab.prelude)
            self.assertIn("inductive ExtEnv where\n  | token : Nat → ExtEnv", elab.prelude)
            self.assertIn("inductive ExtMap (K V : Type _) : Type _ where\n  | token : Nat → ExtMap K V", elab.prelude)
            self.assertIn("class FeeVaultSDK where", elab.prelude)
            self.assertIn("abbrev host_storage_get [s : FeeVaultSDK]", elab.prelude)
            self.assertIn("variable [FeeVaultSDK]", elab.prelude)
            self.assertEqual(
                elab.binders["fee_vault"],
                {
                    "storage": ("host_storage_get",),
                    "auth": ("require_auth",),
                    "math": ("checked_mul_u32",),
                    "cross_call": ("try_invoke_contract",),
                    "other": ("misc_helper",),
                },
            )

    def test_elaborate_composed_deduplicates_types_and_scopes_shared_ops(self):
        with tempfile.TemporaryDirectory() as tmp:
            dir_a = Path(tmp) / "CallerMod"
            dir_b = Path(tmp) / "CalleeMod"
            _write_module(
                dir_a,
                ns="caller_mod",
                funs_ext="open Aeneas\naxiom shared_op (e : ExtEnv) : Result Std.U32\n",
            )
            _write_module(
                dir_b,
                ns="callee_mod",
                funs_ext="open Aeneas\naxiom shared_op (e : ExtEnv) : Result Std.U32\n",
            )
            elab = am.elaborate_composed([("caller_mod", dir_a), ("callee_mod", dir_b)])
            self.assertEqual(elab.prelude.count("inductive ExtEnv where"), 1)
            self.assertIn("class CallerModSDK where", elab.prelude)
            self.assertIn("class CalleeModSDK where", elab.prelude)
            # Shared op name must be scoped inside each module's namespace to avoid collisions.
            self.assertEqual(elab.prelude.count("abbrev shared_op"), 2)
            self.assertNotIn("axiom ", elab.prelude)

            # Conflicting external type definitions across crates fail closed.
            (dir_b / "TypesExternal_Template.lean").write_text("axiom ExtEnv (x : Type _) : Type _\n")
            with self.assertRaisesRegex(CheckError, "conflicting external type"):
                am.elaborate_composed([("caller_mod", dir_a), ("callee_mod", dir_b)])

    def test_fail_closed_on_digest_mismatch_or_unsupported_type(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            mod_dir = root / "EndpointScan"
            _write_module(mod_dir, ns="vault")
            report = root / "report.json"
            report.write_text(
                json.dumps(
                    {
                        "workspace": str(root),
                        "packages": {
                            "vault": {
                                "attempts": [
                                    {
                                        "lean": str(mod_dir / "Funs.lean"),
                                        "artifacts": {"EndpointScan/Funs.lean": "0" * 64},
                                    }
                                ]
                            }
                        },
                    }
                )
            )
            with self.assertRaisesRegex(CheckError, "differs from scan/report.json"):
                am.elaborate_single(mod_dir, crate_ns="vault")
            report.unlink()

            with self.assertRaisesRegex(CheckError, "digest mismatch"):
                am.elaborate_single(
                    mod_dir,
                    crate_ns="vault",
                    expected_digests={"funs_sha256": sha256(b"other").hexdigest()},
                )

            (mod_dir / "TypesExternal_Template.lean").write_text("axiom Bad : Prop\n")
            with self.assertRaisesRegex(CheckError, "unsupported external type"):
                am.elaborate_single(mod_dir, crate_ns="vault")

    def test_wrap_theorem_rejects_forbidden_tokens_and_emits_audits(self):
        with tempfile.TemporaryDirectory() as tmp:
            mod_dir = Path(tmp) / "EndpointScan"
            _write_module(mod_dir, ns="vault")
            elab = am.elaborate_single(mod_dir, crate_ns="vault")

            src = am.wrap_theorem(elab, "vault_ok", "∀ x : Nat, x = x", "intro x\nrfl", local=True)
            self.assertIn("import SorobanLean.ProofAudit", src)
            self.assertIn("#audit_local_soroban_theorem vault_ok", src)
            self.assertIn("#emit_soroban_theorem_type vault_ok", src)
            self.assertIn("#assert_module_standard_axioms", src)

            src_global = am.wrap_theorem(elab, "vault_ok", "True", "trivial", local=False)
            self.assertIn("#audit_soroban_theorem vault_ok", src_global)

            for bad_stmt, bad_tac in (
                ("True", "sorry"),
                ("True", "admit"),
                ("True", "exact sorryAx _ true"),
                ("True", "native_decide"),
                ("True", "theorem cheat : True := by trivial"),
                ("axiom cheat : False", "trivial"),
            ):
                with self.subTest(bad_stmt=bad_stmt, bad_tac=bad_tac):
                    with self.assertRaises(CheckError):
                        am.wrap_theorem(elab, "bad_thm", bad_stmt, bad_tac)


@unittest.skipUnless(_primed_lean_ready(), "requires lake and primed SorobanLean + Aeneas oleans")
class RealLeanVerificationTest(unittest.TestCase):
    def test_verify_theorem_real_lean_and_fail_closed_on_sorry(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            mod_dir = root / "EndpointScan"
            _write_module(
                mod_dir,
                ns="vault",
                types_ext="axiom ExtEnv : Type\n",
                funs_ext="open Aeneas\naxiom host_read (e : ExtEnv) : Result Std.U32\n",
                funs_body=(
                    "namespace vault\n"
                    "def id_u32 (x : Std.U32) : Result Std.U32 := ok x\n"
                    "def read_u32 (e : ExtEnv) : Result Std.U32 := host_read e\n"
                    "end vault\n"
                ),
            )
            elab = am.elaborate_single(mod_dir, crate_ns="vault")

            res = am.verify_theorem(
                REPO,
                root / "ok",
                elab,
                "id_u32_returns_ok",
                "∀ (x : Std.U32), vault.id_u32 x = ok x",
                "intro x\nrfl",
            )
            self.assertTrue(res["axioms_ok"])
            self.assertEqual(len(res["statement_sha256"]), 64)
            self.assertTrue(Path(res["log"]).is_file())

            # Unclosed goal fails closed.
            with self.assertRaises(CheckError):
                am.verify_theorem(
                    REPO,
                    root / "bad_goal",
                    elab,
                    "read_u32_bogus",
                    "∀ [host : VaultSDK] (e : ExtEnv), vault.read_u32 e = ok 0#u32",
                    "intro host e\nrfl",
                )

            # Even if textual guard is bypassed, Lean's axiom audit rejects `sorry`.
            with patch.object(am, "_FORBIDDEN_LEAN", am.re.compile(r"(?!)")):
                with self.assertRaises(CheckError):
                    am.verify_theorem(
                        REPO,
                        root / "sorry_bypass",
                        elab,
                        "read_u32_sorry",
                        "∀ [host : VaultSDK] (e : ExtEnv), vault.read_u32 e = ok 0#u32",
                        "intro host e\nsorry",
                    )


if __name__ == "__main__":
    unittest.main()
