#!/usr/bin/env bash
# Replay one canonical fee bundle with a clean home and no network.
# Requires a trusted local Linux image and the primed dependencies in the tutorial.
set -euo pipefail
wheel=$(realpath -e "${1:?pass an installed-build wheel}")
bundle=$(realpath -e "${2:?pass a fee bundle}")
out=$(realpath -m "${3:?pass a new output directory}")
image=$(docker image inspect --format '{{.Id}}' "${SRBL_IMAGE:?select a trusted local image}")
cd "$(dirname "$0")/../.."
mkdir "$out"
mkdir "$out/input" "$out/results"
git rev-parse HEAD > "$out/revision"
git archive HEAD > "$out/input/tree.tar"
cp "$wheel" "$out/input/"
cp "$bundle" "$out/input/check.srbl"
cat > "$out/input/run.sh" <<'GUEST'
set -eu
export HOME=/tmp/consumer CARGO_HOME=/tmp/consumer/.cargo RUSTUP_HOME=/tmp/consumer/.rustup
export CARGO_NET_OFFLINE=true PIP_NO_INDEX=1 GIT_ALLOW_PROTOCOL=file MATHLIB_NO_CACHE_ON_UPDATE=1
export AENEAS_HOME=/tools/aeneas SRBL_HOME=/tmp/trusted CARGO_BUILD_JOBS=6 LEAN_NUM_THREADS=6
export PATH="$HOME/bin:/tools/lean/bin:/tools:/usr/bin:/bin"
mkdir -p "$HOME/bin" "$RUSTUP_HOME/toolchains" "$CARGO_HOME/registry" "$SRBL_HOME"
for cmd in cargo rustc rustdoc rustup; do ln -s /tools/rustup "$HOME/bin/$cmd"; done
for channel in stable nightly-2026-09-17; do ln -s "/tools/$channel" "$RUSTUP_HOME/toolchains/$channel-x86_64-unknown-linux-gnu"; done
cp -r /cache/index /cache/cache "$CARGO_HOME/registry/"
tar xf /input/tree.tar -C "$SRBL_HOME"
mkdir "$SRBL_HOME/examples/fee-split/lean/.lake"
cp -r /cache/packages "$SRBL_HOME/examples/fee-split/lean/.lake/"
python3 -m venv "$HOME/app"
export PATH="$HOME/app/bin:$PATH"
python -m pip install --no-index --no-deps /input/*.whl
cd "$SRBL_HOME"
rustup default stable
rustup toolchain list
srbl doctor --json > /results/doctor.json
cd "$HOME"
exec srbl recheck "/input/check.srbl" --offline --technical --json --out /results/fresh > /results/result.json
GUEST
echo "$image" > "$out/image"
(cd "$out/input" && sha256sum ./*) > "$out/inputs.sha256"
docker run --rm --pull=never --network none --user "$(id -u):$(id -g)" --cap-drop ALL --security-opt no-new-privileges --entrypoint /bin/bash \
 -v "$out/input:/input:ro" -v "$out/results:/results" \
 -v "$HOME/.rustup/toolchains/stable-x86_64-unknown-linux-gnu:/tools/stable:ro" \
 -v "$HOME/.rustup/toolchains/nightly-2026-09-17-x86_64-unknown-linux-gnu:/tools/nightly-2026-09-17:ro" \
 -v "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0-rc2:/tools/lean:ro" \
 -v "$AENEAS_HOME:/tools/aeneas:ro" -v "$(command -v stellar):/tools/stellar:ro" \
 -v "$(command -v rustup):/tools/rustup:ro" -v "$(command -v wasm-tools):/tools/wasm-tools:ro" \
 -v "$HOME/.cargo/registry/cache:/cache/cache:ro" -v "$HOME/.cargo/registry/index:/cache/index:ro" \
 -v "$PWD/examples/fee-split/lean/.lake/packages:/cache/packages:ro" \
 "$image" /input/run.sh >"$out/log" 2>&1
python3 scripts/compat/compare_replay.py "$out/input/check.srbl" "$out/results/fresh"
