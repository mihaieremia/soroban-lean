#!/usr/bin/env bash
# Rebuild both synthetic contracts in one temporary project or check supplied artifacts.
set -euo pipefail
root=$(cd "$(dirname "$0")/../../.." && pwd)
if [[ $# == 2 ]]; then set -- "$(realpath -e "$1")" "$(realpath -e "$2")"; fi
cd "$root"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
with_source=false
export CARGO_NET_OFFLINE=true MATHLIB_NO_CACHE_ON_UPDATE=1
export CARGO_BUILD_JOBS=${CARGO_BUILD_JOBS:-2} LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
case $# in
  0)
    with_source=true
    unset PYTHONPATH CARGO_TARGET_DIR
    cp -R tests/fixtures/quota/{Cargo.toml,src,tests} "$work/"
    sed 's/fee-split-contract/quota-policy/g' experiments/wasm/fee.lock > "$work/Cargo.lock"
    build_checked_quota() {
      ( cd "$work"
        stellar contract build --manifest-path Cargo.toml --locked --optimize=false --out-dir "$1"
        cp -R src Cargo.lock Cargo.toml tests "$1/"
        cd "$1"
        local cli=(python3 "$root/cli/srbl.py")
        if [[ -n ${SRBL_BIN:-} ]]; then cli=("$SRBL_BIN"); fi
        "${cli[@]}" init --soroban-lean "$root" --json > init.json
        "${cli[@]}" extract --out extracted --json > extract.json
        printf 'import Aeneas\nabbrev soroban_sdk_aeneas_shim.Env := Unit\n' >extracted/ContractAeneas/TypesExternal.lean )
    }
    build_checked_quota minimum
    # Match the checked-add variant in scripts/compat/formula.sh.
    python3 - "$work/src/lib.rs" <<'PY'
from pathlib import Path
import sys
src = Path(sys.argv[1])
src.write_text(src.read_text().replace("if demand > limit { limit } else { demand }",
    "let smaller = if demand > limit { limit } else { demand };\n        smaller + demand")
    .replace("10, 4), 4", "10, 4), 14"))
test = src.parent.parent / "tests/wasm_endpoint.rs"
test.write_text(test.read_text().replace("&7, &3), 3", "&7, &3), 10").replace("&3, &7), 3", "&3, &7), 6"))
PY
    build_checked_quota addition
    set -- "$work/minimum/quota_policy.wasm" "$work/addition/quota_policy.wasm"
    ;;
  2) ;;
  *) echo "usage: $0 [minimum.wasm addition.wasm]" >&2; exit 2 ;;
esac
export SRBL_MIN_WASM="$1" SRBL_ADD_WASM="$2"
for wasm in "$@"; do
  wasm-tools validate "$wasm"
  sha256sum "$wasm"
done
test "$(sha256sum < "$1" | cut -d' ' -f1)" = 6b144d7bda6eb330e4517545ba35e902bb15ca4d32fdb873ce2d5bb26194dd4e
test "$(sha256sum < "$2" | cut -d' ' -f1)" = eca4c8b6aff30314a12d4ce78acc45ad24b8bf0cffcde94c1b684487249a5f61
lake build SorobanLean.Wasm.CheckedArithmetic
proof="$root/experiments/wasm/checked"
lake env lean -R "$proof" -o "$work/Exports.olean" "$proof/Exports.lean"
if "$with_source"; then
  deps=$(cd examples/fee-split/lean && lake env printenv LEAN_PATH)
  for fixture in minimum addition; do
    dir="$work/$fixture/extracted"
    export LEAN_PATH="$dir:$work:$root/.lake/build/lib/lean:$deps"
    for module in TypesExternal Types Funs; do
      file="$dir/ContractAeneas/$module"
      lean -R "$dir" -o "$file.olean" "$file.lean"
    done
    lean "$proof/$fixture.lean"
  done
fi
