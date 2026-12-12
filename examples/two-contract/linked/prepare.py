"""Stage the two original wrappers with shared, extractable Rust decision functions."""
from pathlib import Path
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
repo = here.parents[2]
base = here.parent
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True)
subprocess.run(["git", "init", "-q"], cwd=out, check=True)
(out / ".gitignore").write_text("target/\n.lake/\nmirror/test_snapshots/\n*.llbc\n")
(out / "Cargo.toml").write_text((base / "Cargo.toml").read_text().replace(
    "[workspace]", '[workspace]\nexclude = ["kernel"]'))
shutil.copytree(here / "kernel", out / "kernel", ignore=shutil.ignore_patterns("target", "*.llbc"))
for package, old, new in [
    ("meter", "Self::total(env.clone()).checked_add(delta)", "protocol::add(Self::total(env.clone()), delta)"),
    ("mirror", "next > cap", "protocol::accept(next, cap).is_none()"),
]:
    dest = out / package
    shutil.copytree(base / package, dest, ignore=shutil.ignore_patterns("target", "test_snapshots"))
    path = dest / "src/lib.rs"
    if path.read_text().count(old) != 1:
        sys.exit(f"Changed wrapper {path}")
    path.write_text(path.read_text().replace(old, new))
    path = dest / "Cargo.toml"
    path.write_text(path.read_text().replace("[dependencies]", '[dependencies]\nprotocol = { path = "../kernel" }'))
locks = repo / "tests/fixtures/baseline"
subprocess.run(["patch", "-s", "-o", out / "Cargo.lock", locks / "fee.lock", locks / "counters.patch"],
               check=True)
subprocess.run(["cargo", "tree", "--offline", "--depth", "1"], cwd=out, check=True)

# Reuse the pinned bridge package graph without changing either source checkout.
fee = repo / "examples/fee-split/lean"
lean = out / "lean"
(lean / ".lake").mkdir(parents=True)
(lean / ".lake/packages").symlink_to(fee / ".lake/packages", target_is_directory=True)
shutil.copy(fee / "lean-toolchain", lean)
for name in ("lake-manifest.json", "lakefile.toml"):
    (lean / name).write_text((fee / name).read_text().replace("../../../aeneas-bridge", str(repo / "aeneas-bridge"))
        .replace("FeeSplitAeneas", "Protocol").replace("fee_split_verification", "linked_counters"))
with (lean / "lakefile.toml").open("a") as f:
    f.write('\n[[lean_lib]]\nname = "Linked"\n')
shutil.copy(here / "lean/Linked.lean", lean)
subprocess.run(["bash", here / "extract.sh"], cwd=out, check=True)
