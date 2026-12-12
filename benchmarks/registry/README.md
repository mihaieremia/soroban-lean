# External property panel v1

The [input lock](../panel.lock.json) defines three required properties before
proof search. The [translation series](../README.md) keeps its original 193
endpoint denominator and OpenZeppelin revision. The internal fee, storage and
counter checks qualify the tool separately. Owner acceptance remains pending.

| Case and subject | Independent basis for the requirement | Build |
| --- | --- | --- |
| [Stellar Increment](https://github.com/stellar/soroban-examples/blob/53536cff84f45f2a436f00afd3a9e7eb208cc783/increment/src/lib.rs) · public SDK example | [Client sequence](https://github.com/stellar/soroban-examples/blob/53536cff84f45f2a436f00afd3a9e7eb208cc783/increment/src/test.rs) plus a committed-state requirement for every representable successor | SDK 30, own manifest |
| [OpenZeppelin Capped](https://github.com/OpenZeppelin/stellar-contracts/blob/a6e004220a5fa5319ab400aa509d24229fa3ba4a/examples/fungible-capped/src/contract.rs) · library example | [Boundary cases](https://github.com/OpenZeppelin/stellar-contracts/blob/a6e004220a5fa5319ab400aa509d24229fa3ba4a/examples/fungible-capped/src/test.rs) and the [extension specification](https://github.com/OpenZeppelin/stellar-contracts/blob/a6e004220a5fa5319ab400aa509d24229fa3ba4a/packages/tokens/src/fungible/extensions/capped/mod.rs) | SDK 28, workspace |
| [Script3 Governor](https://github.com/script3/soroban-governor/blob/a2ac6de81055be5bd13e31f922c9546309bfdb8a/contracts/governor/src/contract.rs) · governance framework | [Query interface](https://github.com/script3/soroban-governor/blob/a2ac6de81055be5bd13e31f922c9546309bfdb8a/contracts/governor/src/governor.rs) and [field definitions](https://github.com/script3/soroban-governor/blob/a2ac6de81055be5bd13e31f922c9546309bfdb8a/contracts/governor/src/types.rs) plus preservation of the application value | SDK 20.5, workspace |

These are panel requirements. No maintainer approval, deployment identity or
proof is implied. A reviewer must inspect each locked acceptance criterion,
check the proposition and assumptions against the references, replay a proof
on the extracted computation or a checked refinement, and observe a successful
call on the exact built Wasm. Require evidence for each link and separate any
additional model claims. Credit independently reproduced properties out of
**three**. Retain all failed and unavailable rows. Review IDs identify the
requests and carry no approval.

## Reproduce the inputs

Use Linux x86_64, Python 3.10+, Git (measured with 2.43.0), tar, rustup,
Rust 1.100.1 with wasm32v1-none, Rust 1.81.0 with wasm32-unknown-unknown and
Stellar CLI 30.0.1. The runner accepts a stable toolchain alias only if the
locked Rust and Cargo versions match exactly. Choose disposable directories
outside any upstream checkout. Building runs upstream code.

```bash
set -euo pipefail
scratch=$(mktemp -d)
python3 benchmarks/registry/replay.py --cache "$scratch/cache" --fetch --build --out "$scratch/first"
python3 benchmarks/registry/replay.py --cache "$scratch/cache" --build --out "$scratch/offline"
```

Run `python3 -m unittest benchmarks.registry.test_replay` for the local
recipe and failure checks. Omit `--build` for source verification alone. The local cache contains bare
Git objects. Each output gets fresh tar archives, unpacked workspaces and a
summary. Git and Cargo dependency downloads require `--fetch`. The offline
replay needs the installed tools and primed caches. Each workspace already
contains its upstream Cargo.lock. The script checks exact Git archive hashes,
selected file digests, tool versions, build flags and release Wasm hashes.
There are no submodules at the pinned revisions. Script3 imports votes Wasm at
compile time. Build default-feature votes first and check its digest before
building the governor in the same disposable workspace. That artifact uses
the Cargo release profile without a separate optimizer. The two newer SDKs
require Stellar CLI and use its optimizer.

To prepare a new version, review new pins and requirements separately.
Hash the uncompressed output of `git archive REV` with SHA-256. Use
`inputs(source, case)` and `commands(case)` in [replay.py](replay.py) to
derive the input hashes and recipes. Record the tool version output and digest
each fresh release artifact, including generated inputs. Keep the prior series
and require a separate offline match. Verification never refreshes the lock.
The repository retains metadata only. Each downloaded archive includes the
original LICENSE, whose digest is checked for its case.

## Owner-project intake

Keep owner trials in a separately versioned panel. Obtain explicit owner
permission, a review contact, a dated requirement and acceptance examples
before proof work. Record repository and license, release commit, source and
dependency archives, submodules, generated inputs, SDK and protocol, package,
endpoint, release flags, exact tool versions and deployed or proposed Wasm
digest. Agree on the domain, expected effects, failure behavior, witnesses
and excluded effects. Freeze these inputs and the requested evidence tier.
Preserve private sources in owner-approved storage.

Have a second reviewer replay the released wheel in a fresh environment,
check the source property and run the offline regression on the approved
artifact. Record setup and manual work times, support gaps, evidence links
and the scope signed off by the maintainer. Record deployment correspondence
separately. Until this review is available, production acceptance stays open.
