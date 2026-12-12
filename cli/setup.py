"""Build the offline examples from their canonical project inputs."""
from pathlib import Path
import subprocess
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

from setuptools import setup
from setuptools.command.build_py import build_py


class BuildExamples(build_py):
    def run(self):
        super().run()
        root = Path(__file__).resolve().parents[1]
        cases = {"fee": "fee-split", "storage": "storage-contract", "counters": "two-contract"}
        locks = root / "tests/fixtures/baseline"
        if not (root / "examples/fee-split").is_dir():
            return  # Standalone CLI source distributions can still run existing projects.
        with ZipFile(Path(self.build_lib) / "srbl_core/examples.zip", "w") as archive:
            def add(name, data):
                archive.writestr(ZipInfo(name), data, compress_type=ZIP_DEFLATED)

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


setup(cmdclass={"build_py": BuildExamples})
