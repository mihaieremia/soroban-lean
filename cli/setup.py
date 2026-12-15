"""Build the offline examples from their canonical project inputs."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

from setuptools import setup
from setuptools.command.build_py import build_py


class BuildExamples(build_py):
    def run(self):
        super().run()
        # Git tracks executability but not group write bits. Standardize the
        # copies only, so a shared checkout produces the same wheel metadata.
        for path in Path(self.build_lib).rglob("*"):
            if path.is_file():
                path.chmod(0o644)
        root = Path(__file__).resolve().parents[1]
        cases = {"fee": "fee-split", "storage": "storage-contract", "counters": "two-contract"}
        locks = root / "tests/fixtures/baseline"
        if not (root / "examples/fee-split").is_dir():
            return  # Standalone CLI source distributions can still run existing projects.
        with ZipFile(Path(self.build_lib) / "srbl_core/examples.zip", "w") as archive:
            def add(name, data):
                archive.writestr(ZipInfo(name), data, compress_type=ZIP_DEFLATED)

            adapters = root / "benchmarks/external"
            add("panel.lock.json", (root / "cli/tests/fixtures/panel.lock.json").read_bytes())
            pins = {str(f.relative_to(adapters)): sha256(f.read_bytes()).hexdigest()
                    for f in sorted(adapters.glob("*/*")) if f.is_file() and f.suffix != ".md"}
            add("adapters.json", json.dumps(pins).encode())
            for file in ("certificate.json", "recheck.py"):
                add("export/" + file, (root / "experiments/wasm" / file).read_bytes())
            add("export/goals.json", (root / "examples/verification/fee-restricted.goals.json").read_bytes())
            for key, folder in cases.items():
                source = root / "examples" / folder
                paths = ["lean/lakefile.toml", "lean/lake-manifest.json", "lean/lean-toolchain"]
                if key == "counters":
                    paths += ["suite.json", "theorems.lock.json", "Cargo.toml", "lean/Reconcile.lean",
                              "meter/Cargo.toml", "meter/src/lib.rs", "mirror/Cargo.toml",
                              "mirror/src/lib.rs", "mirror/tests/reconcile.rs"]
                else:
                    paths += ["contract/Cargo.toml", "contract/src/lib.rs", "contract/tests/wasm_endpoint.rs",
                              "aeneas/Cargo.toml"]
                    if key == "fee":
                        module = "FeeSplitAeneas"
                        paths += ["exact-fee.json", "lean/FeeSplitProof.lean", "additional/theorems.lock.json",
                                  "additional/ExactFee.lean", "additional/Signatures.lean"]
                    else:
                        module = "StorageContractAeneas"
                        paths += ["srbl.json", "theorems.lock.json", "lean/StorageContractProof.lean",
                                  f"lean/{module}/FunsExternal.lean"]
                    paths.append(f"lean/{module}.lean")
                    paths += [f"lean/{module}/{f}.lean" for f in ("Funs", "Types", "TypesExternal")]
                for path in paths:
                    add(f"{key}/{path}", (source / path).read_bytes())
                if key == "fee":
                    lock = (root / "experiments/wasm/fee.lock").read_bytes()
                else:
                    lock = subprocess.check_output(["patch", "-s", "-o", "-", locks / "fee.lock",
                                                    locks / f"{key}.patch"])
                if key != "counters":
                    add(f"{key}/aeneas/Cargo.lock", (locks / f"{key}-audit.lock").read_bytes())
                    add(f"{key}/goals.json", (root / f"examples/verification/{key}.goals.json").read_bytes())
                add(f"{key}/" + ("Cargo.lock" if key == "counters" else "contract/Cargo.lock"), lock)


# Setuptools copies the whole build library into a wheel, including files
# left behind by previous builds. Never stage a release in a shared tree.
with TemporaryDirectory(prefix="srbl-build-") as build_base:
    setup(cmdclass={"build_py": BuildExamples}, options={"build": {"build_base": build_base}})
