# Proofs over per-crate duplicate extractions

## The problem

Charon names every item after the crate that defines it. When several
extraction crates each compile the same shared source, for example a `common`
math module pulled in with `#[path]` or copied into each crate, each extraction
contains its own copy:

```
rates_aeneas.common.math.mul_div_half_up
pool_aeneas.common.math.mul_div_half_up
controller.common.math.mul_div_half_up
```

These are distinct Lean constants. Some of the types they mention are distinct
inductives too, such as `rates_aeneas.types.Ray` and `pool_aeneas.types.Ray`.
A proof about one copy says nothing about the others. rs-lending-xlm PR #300
works around this with `sync_copies.py`, which rewrites the RatesAeneas proof
files textually for each crate (3,107 generated lines). The shim crate causes
the same problem: Aeneas names SDK externals after the shim crate, which is why
`SorobanCollectionExternals` needed `bind_soroban_collections <ns>`.

## Options, in order of preference

### 1. Extract the shared code once, as its own crate

If the shared code is a real crate (`fp_core`, `common`) that every contract
crate depends on, extract it once into its own Lean library (`CommonAeneas`).
In each dependent crate Charon treats the dependency's functions as opaque.
Aeneas then emits them in `FunsExternal_Template.lean` under the dependency's
own name, `common.math.mul_div_half_up`, which is exactly the name the shared
library defines. The dependent crate's `FunsExternal.lean` imports
`CommonAeneas.Funs` and declares nothing. Every proof in `CommonAeneas.Proofs`
then applies unchanged, with no copies and no transport.

This needs:

* the shared code to live in a crate, not in `#[path]` includes. Only the
  extraction crates need changing, not production.
* the shared crate's types to be used through that crate (`common::Ray`), so
  that the types also have a single name;
* one Lake package containing all the extracted libraries. Otherwise the shared
  library is built twice and its constants clash.

This is the right fix whenever the production layout allows it. It removes
`sync_copies.py` completely.

### 2. Transport theorems by constant renaming, checked by the kernel

When each crate must carry its own copy, copy the proofs at the `Expr` level
with `transport_theorems`, defined in
[SorobanLeanAeneas/Transport.lean](SorobanLeanAeneas/Transport.lean):

```lean
import RatesAeneas.Proofs.Curve
import SorobanLeanAeneas.Transport

transport_theorems RatesAeneas.Proofs.Curve with
  rates_aeneas => pool_aeneas, RatesAeneas.Proofs => PoolAeneas.Proofs
```

The command copies every declaration of the imported module. Each rule renames
by prefix, and the first matching rule wins. A rule renames both the copies'
own names and every constant they mention: definitions, structure types,
projections, constructors and `match_` auxiliaries. References into the source
crate therefore point at the target crate's own extraction.

It handles the details that textual copying gets wrong:

* Equation lemmas (`f.eq_1`, `f.eq_def`) of the target definitions are
  realised on demand.
* `@[simp]` and `@[step]` are re-applied, which regenerates their
  `mvcgen_spec` and `_simp_n` companions. Definitions keep their reducibility.
* Lean shares identical auxiliary proofs (`f._proof_1`) between definitions in
  one module. An internal auxiliary with no target-side twin therefore keeps
  its source name.
* Dependencies are copied in order.
* It is all or nothing: a failed transport leaves no partial copies behind.
* Structures declared by the transported module are rebuilt as kernel-checked inductives. Their
  constructors, projections, recursors, `casesOn`/`recOn`/`noConfusion` helpers, structure and
  projection metadata, and `@[simp]` projection lemmas move with them.

Nothing about the renaming is trusted. The kernel re-checks every copy against
the target crate's definitions. If two extractions differ, the command fails
and names the first declaration that does not check. A missing target
constant is also reported. The regression
[TransportFixture.lean](TransportFixture.lean) transports a proof module between two identical
crates. The module declares a structure and includes `@[step]` specs and `@[simp]` projection
lemmas. The fixture uses the transported structure API and proofs, then checks that a target whose
payload structure changes a field from `U32` to `U64` is rejected without leaking any partial
declarations.

The command has not yet been tried on the rs-lending-xlm extractions, which
pin a soroban-lean revision without it. The expected limits are:

* the source and target must come from the same source, Aeneas version and
  flags, so that auxiliary names (`loop` bodies, `match_` numbering) line up;
* non-structure inductives (including mutual inductives) and declarations other than definitions,
  theorems and structures are rejected.

### 3. Per-function equivalence lemmas

Where the copies genuinely differ (another crate's constants, a different
integer width), state `to.f x = from.f x` lemmas. For non-recursive functions
these follow by `rfl` after unfolding. Then rewrite with them. This is more
robust but costs one lemma per function, and it does not transport statements
that mention the crates' distinct types.

## Recommendation for rs-lending-xlm

Move the `common` math into a crate shared by the extraction crates (option 1),
and keep a single `CommonAeneas.Proofs`. If that is blocked, replace each
`sync_copies.py` entry with one `transport_theorems` line in the target
library (option 2). Do it one module at a time, deleting the generated copy as
each transport builds.
