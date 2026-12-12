# Two linked Rust decisions

This optional fixture leaves the [model suite](../suite.json) intact. In a new
Git workspace, `prepare.py` substitutes two expressions in the original wrappers.
Meter calls `protocol::add` for checked addition. Mirror calls `protocol::accept`
for its cap decision. Both use the same local [crate](kernel/lib.rs). The
independent Rust function `transaction` models the nested call and atomic state
update. The Soroban host still manages the actual transaction.

From the repository root, use an installed CLI, the pinned Aeneas bundle in
`AENEAS_HOME`, primed Cargo caches and the built fee example's Lake packages.
Choose a fresh workspace and output directory.

```sh
export CARGO_NET_OFFLINE=true MATHLIB_NO_CACHE_ON_UPDATE=1
fixture=examples/two-contract/linked
out=$(mktemp -d)
python3 "$fixture/prepare.py" "$out/work"
srbl suite --workspace "$out/work" --manifest "$fixture/suite.json" --out "$out/run"
```

Preparation adds the local crate offline to the pinned two-contract Cargo.lock
from the baseline fixtures using `patch`. Retain the staged lock and inputs.
The suite checks the regeneration of the generated Lean modules in another
snapshot. It locates the four definitions by exact source spans, checks direct
calls to both decision functions in Rust and Lean, and checks their references
in the relevant [theorem types](lean/Linked.lean). Initialization uses the
empty state. Overflow stops before the caller's cap decision. Late rejection
and success use both decisions. The theorem hashes in `candidate.json` detect
type changes and await independent review.

Review `run/composition.json` alongside `run/report.json`. The latter records
the input digests. The former separates source links, checked model claims and
the four sampled Wasm outcomes. The sampled caller and callee are labels from
the test. The observation records arguments and both counters after each call.
The structural checks cannot establish that the wrappers bind these decisions
faithfully or that the Rust transaction models host behavior exactly.
`composed_source` stays open. No result here establishes SDK, compiler or
runtime equivalence.

As a negative control, copy `suite.json`, `candidate.json` and `extract.sh`
into a new directory, swap the initialization and success assignments under
`composition.obligations`, and rerun the suite with that manifest and a fresh
output. Lean should reject the missing initial-state reference even though all
four theorem hashes and Wasm checks still match.
