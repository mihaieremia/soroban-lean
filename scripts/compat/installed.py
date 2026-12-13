"""Exercise an installed wheel without selecting a live provider."""
import argparse
from importlib.util import module_from_spec, spec_from_file_location
import os
from pathlib import Path
import sys
import tempfile
import unittest

import srbl
import srbl_core

CLI = Path(__file__).resolve().parents[2] / "cli"
OPTIONAL = "test_examples.ExampleVerificationTests.test_live_provider"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--portable", action="store_true", help="omit the example and Lean verdict suites")
    args = parser.parse_args()
    if not args.portable and "SRBL_INTAKE_OUT" not in os.environ:
        scratch = tempfile.TemporaryDirectory(prefix="srbl-intake-")
        os.environ["SRBL_INTAKE_OUT"] = str(Path(scratch.name) / "revision")
    if not sys.flags.isolated or sys.prefix == sys.base_prefix:
        sys.exit("Run the installed virtual environment's python -I scripts/compat/installed.py")
    for module in (srbl, srbl_core):
        if not Path(module.__file__).resolve().is_relative_to(Path(sys.prefix).resolve()):
            sys.exit(f"Expected an installed wheel, got {module.__file__}")
    os.environ.pop("SRBL_LIVE_PROVIDER", None)
    os.environ.update(SRBL_BIN=str(Path(sys.executable).with_name("srbl")), SRBL_E2E="1",
                      CARGO_NET_OFFLINE="true", GIT_ALLOW_PROTOCOL="file", MATHLIB_NO_CACHE_ON_UPDATE="1")
    # unittest discovery inserts cli/ on sys.path, shadowing the installed package.
    suite = unittest.TestSuite()
    # Load the shared synthetic inference fixture before test_protocol_orbits
    # without adding the checkout to the installed interpreter's search path.
    paths = sorted(CLI.glob("test_*.py"), key=lambda p: (p.stem != "test_protocol_spreads", p.name))
    for path in paths:
        if args.portable and path.stem in ("test_examples", "test_verdicts"):
            print(f"Excluded from portable checks: {path.name}", flush=True)
            continue
        spec = spec_from_file_location(path.stem, path)
        module = module_from_spec(spec)
        sys.modules[path.stem] = module
        spec.loader.exec_module(module)
        if args.portable and path.stem == "test_intake":
            print("Excluded from portable checks: installed Soroban workspace builds", flush=True)
            suite.addTests(unittest.defaultTestLoader.loadTestsFromTestCase(module.IntakeTests))
            continue
        suite.addTests(unittest.defaultTestLoader.loadTestsFromModule(module))
    if not suite.countTestCases():
        sys.exit("No CLI tests collected")
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    skipped = [test.id() for test, reason in result.skipped]
    expected = [] if args.portable else [OPTIONAL]
    if skipped != expected:
        sys.exit(f"Expected skips {expected}, got {skipped}")
    return int(not result.wasSuccessful())


if __name__ == "__main__":
    sys.exit(main())
