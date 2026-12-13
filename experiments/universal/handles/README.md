# x.3 Host strong references

From the repository root with the pinned Aeneas installation, Rust sources and
Cargo registry cached locally, choose a fresh output directory.

```sh
out=.srbl/universal/handles/replay
python3 -B experiments/universal/handles/check.py --out "$out"
python3 -B experiments/universal/handles/controls.py "$out"
```

To also check the machine adapter, append
`--machine REPRESENTATION_OLEAN_DIR DELIVERY_OLEAN_DIR` to the first command.
Use the outputs of the matching representation and delivery replays. The
adapter checks the pinned Machine source hash and relies on those already
compiled dependencies. The standalone run needs neither.

The runner reconstructs the host 30.0.1 dependency crate, extracts precise
drops, pins the entire Charon LLBC except the two output location options,
projects register flows and branch literals into Lifetime.lean, then checks
the proof and theorem type hashes. Controls corrupt the final Host drop
register and separately change the generated increment to two. The latter
must compile as a definition and fail when checking the original proof.

## What the proof covers

* Dispatch in src/vm/dispatch.rs clones the caller's Host. The derived Clone
  and generated drop glue in src/host.rs use field zero. The projection checks
  the Rc pointer copy and the strong cell access through RcInnerPtr against
  the register flows in alloc/src/rc.rs. HostHandles.all_returns checks all
  127 syntactic non-unwind alternatives, including ordinary error returns.
  Each loads and clones once and releases that local once after all other
  calls and drops. Some syntactic alternatives may be infeasible.
* On the pinned 64-bit target the maximal count wraps, writes zero and
  aborts before the callback body. Zero at entry violates assert_unchecked.
  Releasing the sole owner transfers to drop_slow, which is deliberately
  opaque. The two-owner premise excludes that branch.
* HostHandles.balance quantifies over an arbitrary middle transformation
  of all Host counts. The final count minus the entry count equals the
  middle's net change at the root, with the equality stated over naturals
  without subtraction. Other counts retain exactly their middle effects.
  HostHandles.neutral specializes to an unchanged count heap.
* SorobanUniversal.Sequence.Represented.restore_balance checks this last
  case for Machine.restore across all projected worlds. That model preserves
  the count heap by definition. It does not establish that production hooks
  or nested execution leave the heap unchanged.

The semantic projection, Rust compiler, Charon, valid Rc allocation and
aliasing, Global allocator behavior, NonNull access, Cell operations, trait
resolution, branch hints and abort semantics remain trusted. The proof uses
a valid caller root, live owner hypotheses and a normal return from the
middle. It excludes unwinding, weak references, last-owner destruction and
actual effects of individual middle calls. It supplies a conditional component
of x.3 and gives no complete import credit.
