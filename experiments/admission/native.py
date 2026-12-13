"""Compare the lowered Tag.from_u8 against all native byte observations."""
import re
import shutil
import subprocess
from pathlib import Path


def generate(directory: Path) -> None:
    output = directory / "Native.lean"
    output.unlink(missing_ok=True)
    shutil.copyfile(Path(__file__).with_name("probe.rs"), directory / "probe.rs")
    manifest = directory / "Cargo.toml"
    entry = '\n[[bin]]\nname = "tag-probe"\npath = "probe.rs"\n'
    if entry not in manifest.read_text():
        with manifest.open("a") as stream:
            stream.write(entry)
    result = subprocess.run(
        ["cargo", "run", "--quiet", "--locked", "--offline", "--bin", "tag-probe"],
        cwd=directory, check=True, stdout=subprocess.PIPE, text=True,
    )
    tags = []
    for byte, line in zip(range(256), result.stdout.splitlines(), strict=True):
        match = re.fullmatch(rf"{byte} ([A-Za-z][A-Za-z0-9_]*)", line)
        if not match:
            raise ValueError(f"invalid tag observation at byte {byte}")
        tags.append(f".ok .{match[1]}")
    table = ",\n    ".join(tags)
    output.write_text(f"""import Admission
import SorobanLean.ProofAudit

namespace AdmissionNative
open Aeneas Aeneas.Std srbl_abi soroban_env_common.val

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

-- Native observations in ascending byte order, including invalid tags.
def observed : List (Result Tag) :=
  [ {table} ]

theorem correct :
    (List.range 256).map (fun n => Tag.from_u8 ⟨BitVec.ofNat 8 n⟩) = observed := by
  rfl

end AdmissionNative
#assert_module_standard_axioms
#emit_soroban_theorem_type AdmissionNative.correct
""")
