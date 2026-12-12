# Repeat an exact fee check offline

This first bundle format covers the canonical `examples/fee-split/exact-fee.json` project, its independent signature, and its reviewed input format. The technical check proves the extracted fee calculation for every pair of u32 inputs under the recorded assumptions. The Wasm regression samples three calls. The bundle establishes no whole-export equivalence.

## Prepare a machine

Use the same trusted checkout revision, installed srbl wheel, host target and tool versions on both machines. Inspect `bundle.json` for the originating tool versions. See the [tool matrix](../../cli/compatibility.json) and [installation workflow](../../.github/workflows/srbl.yml) for Linux setup. Use Python 3.10 or later. Set `AENEAS_HOME` and put Stellar, Cargo, Lean and the installed `srbl` command on PATH. Ensure the same Rust toolchain and wasm32v1-none target are available to builds in the temporary directory as well as in the repository.

Before disconnecting, [prime the fee example](quickstart.md#prime-the-fee-example)
on each machine. Use the same Rustup configuration as the producer, then run
`srbl doctor --json` from the checkout. The restricted export additionally
requires `wasm-tools` 1.263.0.

Keep the Cargo registry, Rust and Lean toolchains, Lake package checkouts and compiled dependencies available locally. Reserve several GiB for a fresh Cargo target. Run offline in an isolated environment if network isolation is required. The CLI enables Cargo offline mode and disables remote Git transports. It relies on locally installed toolchains and trusted dependencies.

## Create and repeat

From the repository root, choose unused output paths. The original source and lock bytes must match the installed example.

```sh
srbl check --manifest examples/fee-split/exact-fee.json --offline --technical --out original --json
srbl bundle --run original --out fee.srbl --json
sha256sum fee.srbl
```

Transfer the bundle and compare its SHA-256 with a value obtained independently from the producer. On the prepared destination, run the following command from the trusted checkout.

```sh
srbl recheck fee.srbl --soroban-lean "$PWD" --offline --technical --out repeated --json
```

Open `repeated/result.md` and `repeated/result.json`. Check the status, claims, assumptions, missing obligations and changed input names. The fresh logs and review draft are in `repeated/verification/`. Each attempt needs a new directory. Remove `--technical` to require independent approval. A replay can add requirements such as `--require wasm_export`. The latter remains incomplete with this example. A release check always retains the review requirement. Supply the [protected review pin](../verification/REVIEW.md) independently for an approved decision.

## What travels

The archive contains only the installed fee example inputs and locks, original contract Wasm for digest comparison, JSON reports, review draft, optional supplied decision and a tool manifest with member digests. It omits build caches, raw logs, provider configuration, unrelated project files and the original run path. Check that the included reports and reviewer text are suitable for the recipient before sharing.

The archive is an unsigned ZIP. Digests detect corruption. The checker compares the source bytes with the installed example and rebuilds from that trusted copy in a new directory. It does not execute programs from the archive or import a saved verdict. It rebuilds Wasm, samples the rebuilt artifact, reruns extraction, checks the Lean proof and independent signature, and compares implementation, dependency, tool and statement fingerprints. Run paths and Charon output destinations are excluded from the comparison. A different target, toolchain, dependency body or generated implementation can change the fingerprint.

Exit 0 means the selected scope was satisfied. Missing toolchains, unavailable dependencies or malformed archives return 2. Repeat the preparation steps on a connected machine if caches are absent. Missing review or unsupported scope returns 3. Changed reviewed inputs or artifact mismatches return 4. Consult [the evidence contract](../verification/CONTRACT.md) for all priorities.

## Optional restricted export

For the additional compiled property, install wasm-tools 1.263.0 and use the exact checkout containing the [verifier and certificate](../../experiments/wasm/README.md). From a prepared checkout with the historical fee lock, stage the archived bytes and choose unused output names.

```sh
python3 -c 'from pathlib import Path; open("split.wasm","xb").write(bytes.fromhex(Path("experiments/wasm/fee.wasm.hex").read_text()))'
srbl check --manifest examples/fee-split/exact-fee.json \
  --goals examples/verification/fee-restricted.goals.json \
  --artifact split.wasm \
  --certificate experiments/wasm/certificate.json --offline --technical --json --out compiled
srbl bundle --run compiled --out compiled.srbl
srbl recheck compiled.srbl --offline --technical --json --out replay
```

The check hashes the supplied artifact before rebuilding and compares the fresh build to that input. The review draft pins the certificate and the restricted goal. Replay selects the matching local verifier and reruns the Lean proof. Each execution retains its own log digest since paths and timings vary. The proof covers all canonical u32 inputs, a fresh instance, the modeled vector operation, preserved application state and restored stack. Production metering and fidelity of the restricted protocol 28 model are assumptions. The stronger resource requirement in `fee-export.goals.json` stays open. Supplying the restricted certificate for that goal is rejected.

## Isolated Linux replay

The optional [container runner](../../scripts/compat/isolated.sh) checks a single trusted technical bundle with a clean home, a Git archive of HEAD and networking disabled. It installs the supplied wheel offline, copies only cached crate archives, registry indexes and Lean packages, and mounts the specified tools read-only. The runner compares the entire parsed review draft and, for the export, verifies the fresh Lean log digest. It does not import the producer's target directory or credentials.

Use a local Ubuntu 24.04 x86_64 image with Bash, GNU core utilities, Git, a C toolchain, Python 3 and venv. Select its immutable local image ID. The host needs Docker, Python 3 and the tools under their default Rustup, Cargo and Elan directories. Set AENEAS_HOME and put rustup, stellar and wasm-tools on PATH. The stable Rustup installation must match the original build and nightly-2026-09-17 must be installed. Allow at least 15 GiB of disposable container space per run.

```sh
export SRBL_IMAGE="$(docker image inspect --format '{{.Id}}' "$LOCAL_IMAGE")"
bash scripts/compat/isolated.sh "$WHEEL" fee.srbl .srbl/offline-source
bash scripts/compat/isolated.sh "$WHEEL" compiled.srbl .srbl/offline-compiled
```

The measured producer used Rust 1.100.1 as the default. Explicitly setting RUSTUP_TOOLCHAIN to stable changed the recorded build environment even though Cargo and Rust versions matched. Both rechecks returned 4 in that configuration. Retain the producer's original configuration and examine `provenance.json` if a build changes. Report paths, tool checks and outputs are in the new directory. A container on the producer's host still shares its kernel and tool installations. Independent machine qualification remains separate.

## Compare the same bundle across machines

Keep the original bundle unchanged. On the producer, after a fresh
technical replay, create a receipt. On a second machine, independently
replay those same bytes, then compare against the producer receipt.

```bash
python3 scripts/compat/compare_replay.py fee.srbl producer-run > source-receipt.json
python3 scripts/compat/compare_replay.py fee.srbl independent-run --match source-receipt.json
```

Repeat for the compiled bundle with its own receipt. The comparison checks
the current run against the original goal, review inputs and certificate.
It also compares the bundle digest, canonical JSON digest of the entire
review draft, requested scopes and review status with the first receipt.
Keep both output directories and machine identities. A matching receipt
alone cannot establish that the runs used different machines.
