#!/usr/bin/env bash
# Compare the working checkout with a disposable copy of the committed files.
set -euo pipefail
cd "$(dirname "$0")/../.."
dest=${1:?pass a fresh wheel directory}
mkdir "$dest"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
git archive HEAD | tar -xf - -C "$work"
export SOURCE_DATE_EPOCH="${SOURCE_DATE_EPOCH:-$(git log -1 --format=%ct)}"
python3 -m pip wheel --no-deps ./cli --wheel-dir "$dest"
# Simulate leftover output from running an older CLI in a shared checkout.
mkdir -p "$work/cli/build/lib/__pycache__" "$work/cli/build/lib/srbl_core"
touch "$work/cli/build/lib/__pycache__/stale.pyc" "$work/cli/build/lib/srbl_core/obsolete.py"
chmod g+w "$work/cli/srbl_core/starters/lean-verify.yml"
python3 -m pip wheel --no-deps "$work/cli" --wheel-dir "$work/wheels"
cmp "$dest"/srbl-*.whl "$work"/wheels/srbl-*.whl
python3 - "$dest"/srbl-*.whl <<'PY'
from hashlib import sha256
from pathlib import Path
import sys
from zipfile import ZipFile

wheel = Path(sys.argv[1])
with ZipFile(wheel) as archive:
    names = archive.namelist()
    if "srbl_core/examples.zip" not in names or any(
        name.endswith((".pyc", "/obsolete.py")) or "__pycache__/" in name for name in names
    ):
        sys.exit("Incomplete wheel or stale build output")
record = f"{sha256(wheel.read_bytes()).hexdigest()}  {wheel.name}\n"
wheel.with_name("SHA256SUMS").write_text(record)
print(record, end="")
PY
