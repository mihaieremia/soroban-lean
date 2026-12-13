#!/usr/bin/env bash
# Use the common synthetic native and Wasm build harness with this fixture.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
out=${3:?pass native and guest inventory Cargo.lock files and a fresh output directory}
mkdir "$out"
cp "$src/lib.rs" "$src"/../effectful-storage/{check,guest}.sh "$out/"
bash "$out/check.sh" "$1" "$2" "$out/run"
