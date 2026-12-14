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

When each crate must carry its own copy, theorems can be copied at the `Expr`
level rather than as source text. A command

```lean
transport_theorems RatesAeneas.Proofs (from := rates_aeneas) (to := pool_aeneas)
```

walks the source module's theorems. It renames every constant under
`rates_aeneas` (definitions, inductives, constructors, recursors, `match_`
auxiliaries) to its `pool_aeneas` counterpart, and re-adds each theorem under
the target namespace. `bind_soroban_collections` in
[SorobanCollectionModel.lean](SorobanCollectionModel.lean) already has the
mechanics: a dependency-ordered copy with renaming, `addDecl`, and
`enableRealizationsForConst`.

Soundness needs no trust in the renaming. The kernel re-checks every
transported proof against the target crate's own extracted definitions. If two
copies differ, transport fails loudly at build time. A text-sync tool can
instead drift silently until the next build.

Points to handle:

* Equation lemmas (`f.eq_1`, `f.eq_def`) are realised on demand. Before
  renaming references to `from.f.eq_n`, realise `to.f.eq_n` with
  `Lean.Meta.getEqnsFor?`. Otherwise the copied proof refers to a missing
  constant.
* Only theorems are copied. The target definitions already exist, from the
  target extraction.
* The extractions must agree up to renaming. This includes Aeneas' generated
  auxiliaries (`loop` bodies, `match_` numbering), which holds when the same
  source is extracted with the same Aeneas version and flags.
* `@[simp]`, `@[step]` and other attributes are not copied implicitly. The
  command should re-apply the ones present on the source.

### 3. Per-function equivalence lemmas

Where the copies genuinely differ (another crate's constants, a different
integer width), state `to.f x = from.f x` lemmas. For non-recursive functions
these follow by `rfl` after unfolding. Then rewrite with them. This is more
robust but costs one lemma per function, and it does not transport statements
that mention the crates' distinct types.

## Recommendation for rs-lending-xlm

Move the `common` math into a crate shared by the extraction crates (option 1),
and keep a single `CommonAeneas.Proofs`. If that is blocked, implement
`transport_theorems` (option 2) in `SorobanLeanAeneas` by generalising
`bind_soroban_collections` to copy theorems only, renaming one prefix to
another. It should replace `sync_copies.py` one module at a time, with the
kernel re-checking each copy.
