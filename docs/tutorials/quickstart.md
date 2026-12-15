# Run your first Soroban proof

Choose the Lean-only path to read a storage theorem or the CLI path to verify
Rust and run Wasm samples. Both paths use the same [repository](../../README.md).
Start in a fresh checkout. The first setup downloads dependencies. No provider
account, wallet or deployed contract is needed.

```bash
git clone https://github.com/mihaieremia/soroban-lean.git
cd soroban-lean
```

## Lean only

With Elan installed, Lake selects the version in [lean-toolchain](../../lean-toolchain).

```bash
lake build SorobanLean
lake env lean examples/storage-update/LimitProof.lean
```

Read [the proof](../../examples/storage-update/LimitProof.lean) starting with
`updateLimit_reads_back`. This checks a storage model. Continue below for a
proof about extracted Rust.

## Install the CLI

Use Python 3.12 with venv and pip, Git, and GNU patch. On macOS, install
`gpatch` with Homebrew and put `$(brew --prefix gpatch)/libexec/gnubin` first
on PATH. The CLI supports Python 3.10 and later. The Linux installer below
uses Python 3.12.

```bash
export SRBL_HOME="$PWD"
python3 -m venv .srbl/venv
source .srbl/venv/bin/activate
python -m pip install ./cli
srbl --version
srbl demo --json
```

The last command lists three examples. It does not execute a proof. In a new
shell, set `SRBL_HOME` to this checkout and activate the environment again.

## Prepare the Rust and Lean toolchains

The pinned extractor is available for **Linux x86_64**. Use that platform for
the remainder of this guide. Start with Rustup, Elan, curl, jq, a C compiler,
pkg-config and OpenSSL development headers. The [installer](../../cli/install_ci_tools.py)
checks the SHA-256 values of Stellar CLI and the bundled Charon and Aeneas
executables against the [version matrix](../../cli/compatibility.json).

```bash
rustup toolchain install 1.100.1 --profile minimal --target wasm32v1-none
rustup toolchain install nightly-2026-09-17 --profile minimal \
  --component rustc-dev,rust-src,llvm-tools-preview
export RUSTUP_TOOLCHAIN=1.100.1
elan toolchain install "$(cat lean-toolchain)"
python cli/install_ci_tools.py "$SRBL_HOME/.srbl/tools" > .srbl/tools.json
export AENEAS_HOME="$(jq -er .aeneas_home .srbl/tools.json)"
export PATH="$(jq -er .stellar_bin .srbl/tools.json):$PATH"
srbl doctor --json
```

Run the installer once per tools directory. In later sessions reuse the
`export` commands. Check that the tool probes succeed before continuing.
For reproducing someone else's bundle, match their Rustup configuration
exactly. An environment override can change the recorded build identity.

## Prime the fee example

From the repository root, copy the two pinned dependency locks only when
absent. A mismatch stops the setup so you can inspect the difference.
This step also prepares the dependencies used by the wheel's offline demo.

```bash
(
  set -eu
  fee=examples/fee-split
  for pair in "contract experiments/wasm/fee.lock" "aeneas tests/fixtures/baseline/fee-audit.lock"; do
    set -- $pair
    lock="$fee/$1/Cargo.lock"
    if test ! -e "$lock"; then cp "$2" "$lock"; fi
    cmp "$2" "$lock"
    cargo fetch --locked --manifest-path "$fee/$1/Cargo.toml"
  done
  cd "$fee/lean"
  lake exe cache get
  lake build FeeSplitAeneas
)
```

## Check the result

```bash
srbl demo fee --json
```

Look for `"status": "passed"` and `"review": "required"`. Open
`verification/report.md` under the returned `run` directory. The proof
covers all u32 input pairs under its assumptions. The separate Wasm tests
cover specific calls. The JSON includes a `repeat` command for another fresh run.

To see the requested evidence and remaining obligations explicitly, run the
scoped fee check from this checkout.

```bash
srbl check --manifest examples/fee-split/exact-fee.json \
  --goals examples/verification/fee.goals.json --technical --offline --json
```

Inspect `claims[0].requested`, `evidence`, `missing` and `assumptions`. The
`--technical` flag permits an unsigned technical result. Without it, a missing
independent review keeps the check incomplete. See [exit codes](../verification/CONTRACT.md)
and [the evidence contract](../verification/CONTRACT.md).

## Next steps

- [Bring your own contract](../../cli/README.md#bring-your-own-contract) to create a draft plan.
- See [Model coverage](../MODEL_COVERAGE.md) for storage, authorization, and cross-contract model anchors.
- Run `srbl bundle` / `srbl recheck` to compare a fresh run against recorded evidence.
