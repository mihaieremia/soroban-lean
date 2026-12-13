# Ledger getter dependency inventory

Run from the repository root with the pinned Charon binary under
`AENEAS_HOME`, Python 3.11 or later and the locked crates cached.
The output directory must be new.

```sh
python3 -B experiments/universal/family/check.py --out .srbl/getter-family
python3 -B experiments/universal/family/controls.py .srbl/getter-family
```

This checks source identity and generates an extraction worklist. It awards
**zero production certificates**. The first target remains
[x.3](../BOUNDARY.md). Its body starts after callback dispatch and ends before
result marshalling. Neither the wrapper nor this inventory covers that full
callback.

[check.py](check.py) uses the [independent inventory](../replay/inventory.py)
to verify the locked Linux dependency graph, cached crate sources, 30.0.1
interface and 200 protocol-30 imports. It emits one Rust wrapper per getter
from the actual interface, then invokes Charon separately on each root.
The wrapper must call the expected production method at its pinned source
span. Each graph must include the ledger borrow helper, RefCell borrow,
and shared-reference destructor. The report pins the complete monomorphized
LLBC except the two output path options. This is a separate extraction
from the Aeneas proofs.

| Order | Import | Ledger data | Additional work beyond shared state access |
|---|---|---|---|
| 1 | x.3 | sequence number | U32 return and first full callback |
| 2 | x.2 | protocol version | protocol helper |
| 3 | x.8 | sequence number and maximum TTL | checked deadline, overflow error |
| 4 | x.4 | timestamp | immediate U64 or allocated object |
| 5 | x.6 | network ID | metered copy, object allocation and export |

## Reading report.json

Each getter has an independent numeric ID space. Its `root` is the production
method. `nodes` includes all extracted function declarations and their source
spans, macro origins where present, direct call and drop references,
global references and initializer functions. Repeated edges denote separate
sites in MIR. They do not predict execution frequency. `structured` means
Charon supplied a body. Intrinsics and opaque dependencies remain separate.

The reachable list follows statically named calls, drops and initializer
functions. The graph conservatively retains other declarations as well.
Unresolved calls carry a digest of their LLBC node. The x.4 extraction
contains a trait call and an unlinked conversion declaration. Both x.4 and
x.8 have pinned Charon diagnostics for generic trait translation in
`host/error.rs`. Even x.3 has opaque error and runtime operations. No
successful inventory establishes closed execution semantics.

`shared_sites` groups matching source and macro locations to plan future
work. Matching source locations can denote different specializations and
cannot transfer a proof from one getter to another. Ledger fields and
additional obligations are review annotations tied to the pinned extraction.
Model references come from the existing CLI inventory. All five production
correspondence statuses remain open.
