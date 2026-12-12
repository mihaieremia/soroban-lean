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

## Compare the Rust transition with the decoded SDK model

Use the same prerequisites and a fresh output directory. Set `SRBL_BIN` to an
installed CLI if `srbl` is outside your PATH.

```sh
out=$(mktemp -d)
CARGO_BUILD_JOBS=6 python3 scripts/compat/linked.py --out "$out/host"
```

The runner stages the original suite and adds five [candidate type
fingerprints](host-candidate.json) for [LinkedHost](lean/LinkedHost.lean).
It rejects overlapping names and checks the four original fingerprints unchanged.
All candidates still require independent review.

* `empty` checks both missing slots decode as zero. `write_spec` shows that the
  model's update equals `Storage.putContractData` for the instance key `TOTAL`.
* `correspondence` compares the extracted `protocol::transaction` with
  `LedgerState.runTx` around Mirror's nested `SDK.Invocation.invoke` call to Meter.
  It quantifies over both initial counters, the delta, cap and host state.
  The two contracts must differ, the host must permit the nested call, and
  each counter must be missing or decode as a u32. The result after erasing
  error details and both counter reads agree. Every other storage slot is unchanged.
* `late_rejection` checks Meter has staged the new value while Mirror still
  reads its original value before the outer error. `overflow` checks failure
  in Meter. Both paths use the host rollback relation, including storage, TTL,
  authorization handling and the committed event projection. The model uses
  a generic error for overflow. It does not predict the VM trap code.

The [extra regression](observed.rs) registers two instances of Meter and one
Mirror from the freshly built Wasm. It starts with unequal slots, reads raw
instance storage through the test host, and compares five consecutive outcomes
with the same Rust transaction. The third instance must keep its sentinel value.
The first rejection must leave Mirror's key absent, even though its getter
would return zero. In `host/run/observations-instances.json`, addresses and
raw values are ordered Meter, Mirror, untouched Meter. Caller and callee
labels identify the test scenario. The test samples state before and after each
call and cannot see the intermediate write inside a rejected invocation.

Inspect `host/run/report.json` and `host/run/composition.json`. The runner also
requires proof failures in `host/WrongContext.log` and `host/WrongCap.log`
when the callee uses the caller's storage or the cap is relaxed by one.

The decoded dispatch and wrapper control flow are handwritten. The proof
assumes restored instance data and sufficient budget. Mapping those wrappers
to their compiled executions, instance flush, and production host fidelity
remains open. The additional observations provide sampled evidence only.

The runner also reads the actual compiled imports from each artifact and
checks the recorded Wasm digest. The generated aliases in `host/run/meter.lean`
and `host/run/mirror.lean` must elaborate. Both use three storage operations.
Mirror also uses `call` and `vec_new_from_linear_memory`. The latter has a
[single-u32 round-trip lemma](../../../SorobanLean/Host/LinearMemory.lean)
assuming correct handle translation, integrity checking, bounds and available
resources. The alias check leaves guest memory and dispatch correspondence open.
