#!/usr/bin/env bash
set -euo pipefail
if (( $# > 1 )); then echo 'usage: check-export.sh [ORIGINAL.wasm]' >&2; exit 2; fi
dir=$(cd "$(dirname "$0")" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
scratch=$(realpath "$scratch")
export SRBL_FEE_WASM="$scratch/contract/target/wasm32v1-none/release/fee_split_contract.wasm"
mkdir -p "$(dirname "$SRBL_FEE_WASM")" "$scratch/compiled"
python3 - "$dir/fee.wasm.hex" "$SRBL_FEE_WASM" <<'PY'
from pathlib import Path
import sys
Path(sys.argv[2]).write_bytes(bytes.fromhex(Path(sys.argv[1]).read_text("ascii")))
PY
if (( $# == 1 )); then
  cmp "$1" "$SRBL_FEE_WASM" || { echo 'refused: artifact differs from pinned fee module' >&2; exit 1; }
fi
cd "$dir/../../examples/fee-split"
sha256sum -c <<DIGESTS
d1504653d8282356354836b515b7f055df198847f268d8d401f455a7a9d8d9f3  $SRBL_FEE_WASM
10a8a960551ea95eb71cf284d52dc99e3f58e8bea0679cb6f6bb1de5f445b2bd  $dir/fee.lock
e7e741e171073c44630f7a3b632284525745b465ad86199385396c58f40a16e7  contract/Cargo.toml
d53dd7538f904333e025a2561bde61e3261cdb1956a65a9275f1354ac903854e  contract/src/lib.rs
DIGESTS
wasm-tools --version | grep -E '^wasm-tools 1\.263\.0( |$)'
wasm-tools validate "$SRBL_FEE_WASM"
cp compiled/FeeWords.lean "$scratch/compiled/"
cd lean
export LEAN_PATH="$scratch"
lake build FeeSplitAeneas SorobanLean.ProofAudit
for spec in ../additional/ExactFee "$scratch/compiled/FeeWords" "$dir"/{Fragment,FeeModule,FeeMemory,FeeSteps,FeeExport,FeeCases,FeeGoal}; do
  lake env lean -s 65536 --root "$(dirname "$spec")" -o "$scratch/$(basename "$spec").olean" "$spec.lean"
done
wc -c "$scratch"/Fee{Module,Memory,Steps,Export,Cases}.olean
