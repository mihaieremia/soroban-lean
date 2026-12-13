# Enforcing ledger footprints in host 30.0.1

This is a conditional component replay. It contributes **zero complete
import certificates**. It targets the production `Footprint::enforce_access`
method at `storage.rs` line 134, shared by six protocol 30 ledger imports.

With the pinned Charon binary under `AENEAS_HOME`, local Rust dependencies
and the repository Lean toolchain, choose a new output directory.

```sh
out=.srbl/ledger-access
python3 -B experiments/universal/ledger_access/replay_access.py --out "$out"
python3 -B experiments/universal/ledger_access/controls.py "$out"
```

## Extraction and proof

[extract.py](extract.py) uses the [production inventory](../replay/inventory.py)
to verify the locked x86_64 Linux Cargo graph, crates and host interface.
It emits thin Rust roots for `has_contract_data`, `get_contract_data`,
`del_contract_data`, `put_contract_data`, `extend_contract_data_ttl` and
`extend_contract_data_ttl_v2`. Each must invoke a nonlocal host method and
have a statically named path to the decision. Static reachability does not
mean every call visits the footprint. In particular, instance storage
takes a separate path. The graph in `report.json` retains all declarations,
opaque calls, unresolved references, edges, source lines and diagnostics.
The full monomorphized LLBC is pinned apart from the two destination options.

[project.py](project.py) executes the structured LLBC at the method boundary,
specializing the two requests against four outcomes of the one metered map
lookup. The lookup is opaque and can return an arbitrary error. On denial
the execution follows the actual conversions through `HostError::from`,
`Error::from_type_and_code` and the Val bit operations, checking the error
word and empty debug information. The evaluator visits 14 structured
functions, including constant initializers. The result is a generated
`LedgerAccess.lean` decision with eight cases and the extracted word.

[AccessProof.lean](AccessProof.lean) connects these cases to the existing
storage permission model. The replay recompiles local Lean dependencies,
checks eleven statement hashes and the standard axiom policy, and requires
Lean to reject a lost lookup error, a wrongly permitted write and an altered
denial word. The separate controls trace the read and write request constructors
through both storage helpers. They check that both helpers occur in the
static closure of `put_contract_data`, that delete reaches the write helper,
and that has, get and the two TTL roots reach the read helper. Mutations
cover wrong request, opaque body, changed lookup operands and error code. No manually
generated fixture serves as the production decision.

## Limits

Trust the Rust compiler, Charon monomorphization, valid Rust references,
the specialized LLBC evaluator and the Lean kernel. Charon reports two
warnings about generic trait variables at `host/error.rs` line 170.
The pinned concrete conversion bodies are structured and traversed, but the
replay cannot establish compiler fidelity. The evaluator specializes
normal returns, including Rust errors. It does not interpret unwind paths.
Map lookup, key identity, memory safety and exact resource debits remain
assumptions or open duties. The theorem preserves a supplied post-lookup
state. It does not compute that state. Storage continuations and TTL checks
use Lean models. Subsequent error decoration, guest dispatch, effects,
commit and rollback require separate implementation correspondence.

## Extending the proof through the metered lookup

Use the first clean output as input to a second extraction.

```sh
metered=.srbl/ledger-access-metered
python3 -B experiments/universal/ledger_access/replay_metered.py --access "$out" --out "$metered"
python3 -B experiments/universal/ledger_access/check_metered.py --access "$out" --out "$metered"
```

The second extraction includes `MeteredOrdMap::get`, `charge_access` and
the declared sizes used by the footprint specialization. The
[executor](metered.py) checks six lookup cases. For every case it also
runs the enclosing Rust decision on both read and write requests and
checks the order of the search, charge and slice operations. The
[combined theorem](MeteredProof.lean) covers arbitrary search outcomes,
indices, slot values, charge outcomes and post-charge state. Search error
or absence skips the additional charge. A hit requests a 25-byte MemCpy
charge before indexing. A failed charge retains the supplied resulting
state. An unavailable index after charge yields Object/InternalError.
The byte count is a cost-model input specific to this map specialization.
It is neither the CPU charge nor total lookup cost.

The replay rebuilds the parent Lean sources in the new output, checks
two more statement hashes and rejects changed charge size and discarded
post-charge state. Separate controls change the extracted declared size,
the cost dimension and the lookup body. The extended projection still
takes `find` as a boundary including its search charge and comparison
effects. It assumes standard saturating unsigned arithmetic, identity
budget access, valid vector dereference and a supplied slice projection
and budget transition. This extension also earns zero import credit.

## Composing the search charge

```sh
python3 -B experiments/universal/ledger_access/replay_search.py \
  --access "$out" --metered "$metered" --out .srbl/ledger-access-search
```

Alternatively run all three stages in a new directory with
`bash experiments/universal/ledger_access/run.sh .srbl/fresh-ledger`.

The [search projection](search.py) uses the extended pinned LLBC, runs
`find` and `charge_binsearch` and delegates the lower binary search to a
callback with comparison effects. The vector length stays symbolic up to
the identity cast and the leading-zero count. Specializing all 65 possible
counts covers every 64-bit length, even beyond reachable map sizes.
The generated charge table comes from the declared sizes and arithmetic
in the production code. [SearchProof.lean](SearchProof.lean) checks that
the initial MemCpy byte count equals 25 times one plus the bit length
and that subsequent effects flow through lookup and permission checking.
Errors can originate at either charge, during comparison, at a missing
index after a hit, or from insufficient permission. Costs of actually
comparing keys and the transition implementing each charge remain
parameters. The two additional statements are checked against freshly
rebuilt dependencies. Controls change a charge-table entry and discard
the state produced by the search charge. Neither is accepted.
