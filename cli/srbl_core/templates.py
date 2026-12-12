"""Model-only Lean starters shared by the wheel and the legacy generator."""
import json
from pathlib import Path
import re

from .execution import require
from .project import create_files

STARTERS = Path(__file__).with_name("starters")
LIBRARY = "https://github.com/mihaieremia/soroban-lean.git"
REVISION = "7a4cc4074ef6b4d072524232121dca3fa55c92c5"
TOOLCHAIN = "leanprover/lean4:v4.36.0-rc2\n"


def add_arguments(parser):
    group = parser.add_argument_group("standalone Lean model (without Rust extraction)")
    group.add_argument("--template", choices=("minimal", "oz-token", "oz-vault"))
    group.add_argument("--contract-name")
    group.add_argument("--target-dir", type=Path)
    group.add_argument("--soroban-lean-rev", default=REVISION)
    group.add_argument("--soroban-lean-url", default=LIBRARY)


def init(args):
    require(args.contract_name and args.target_dir, "--template needs --contract-name and --target-dir")
    require(not args.soroban_lean and not args.package and not args.contract,
            "model templates cannot be combined with Rust contract selection")
    spaced = re.sub(r"([a-z0-9])([A-Z])", r"\1 \2", args.contract_name.strip())
    words = re.findall(r"[A-Za-z0-9]+", spaced)
    require(words, "contract name must contain at least one alphanumeric character")
    if words[0][0].isdigit():
        words.insert(0, "Contract")
    name = "".join(word.capitalize() for word in words)
    package = "_".join(words).lower()

    def render(filename):
        text = (STARTERS / filename).read_text()
        return text.replace("@NAME@", name).replace("@PACKAGE@", package)

    lake = render("lakefile.toml.in")
    lake = re.sub(r'"@(URL|REV)@"', lambda m: json.dumps(
        args.soroban_lean_url if m[1] == "URL" else args.soroban_lean_rev), lake)
    files = {
        "lean-toolchain": TOOLCHAIN,
        "lean/lean-toolchain": TOOLCHAIN,
        "lean/lakefile.toml": lake,
        "lean/Audit.lean": "import SorobanLeanAeneas.Audit\n",
        f"lean/{name}Proofs.lean": render(args.template + ".lean.in"),
        "run.sh": render("run.sh.in"),
        ".github/workflows/lean-verify.yml": render("lean-verify.yml"),
    }
    target = args.target_dir.resolve()
    create_files({target / path: content for path, content in files.items()})
    runner = target / "run.sh"
    runner.chmod(runner.stat().st_mode | 0o111)
    return {"template": args.template, "created": [str(target / p) for p in files]}
