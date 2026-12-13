# Production host object visit

Run from the repository root with the pinned Rust and Aeneas tools and local
Cargo and Lake dependencies. Choose a fresh output directory.

```sh
out=.srbl/objects-lookup/replay
python3 -B experiments/handle-extraction/lookup/check.py --out "$out"
python3 -B experiments/handle-extraction/lookup/controls.py "$out"
```

The runner rebuilds [HostLookup](../README.md), then calls the public
`EnvBase::check_obj_integrity` of soroban-env-host 30.0.1 through a minimal
Rust caller. Charon extracts the production implementation in host.rs:813,
its callback at line 815 and `visit_obj_untyped` in host_object.rs:473.
The Linux x86-64 precise-drop structured LLBC is pinned in full except for
the two Charon output destination options. The generated Lean projection,
input sources, tool ID and all nine theorem types are pinned separately.

## Checked components

* `project.py` validates the register edges from the caller's object to
  the visitor and its callback, the charge, borrow, parity test and absolute
  object index, the two dereferences and the slice index, the Some and None
  branches, and the callback's dispatch on the slot and tag. It reads all
  16 expected tag bytes and the three error pairs from those branches.
* `Projection.lean.in` is a restricted structural projection. The projection
  calls the previously extracted object handle and tag-byte operations and
  the host parity and index bodies. For a successfully borrowed table it
  uses the Aeneas `Vec.deref` and `Slice.get` with the usize instance.
* `VisitProof.lean` checks the slot discriminant correspondence and lookup
  at every index, then relates the projected result to `GuestAbi.check` on
  canonical object words under `ObjectTable.Related`. This includes relative
  references passed to the absolute lookup, absent indices and wrong tags.
  The equality for missing objects assumes diagnostic payload conversion
  succeeds. A separate theorem covers failure of that conversion.
* `admitted_visit` composes the prior guest admission proof with this
  projection. Every admitted object has a relative index, absolute index
  and concrete represented slot whose visit succeeds if its charge and
  borrow succeed. The diagnostic conversion result can be arbitrary here.
* Controls change the LLBC index register and require rejection before
  emission. A second mutation changes the MapObject discriminant, checks
  that the altered projection still compiles and requires the original
  discriminant theorem to fail.

## What remains open

This is conditional evidence for one internal host operation. The projection
and extraction tools are trusted. The Rust control skeleton is checked by
the projector and pins, not translated end to end by Aeneas. It treats the
identity Object conversion, raw tag selection on object words, Result
branching and residual propagation as their conventional semantics. Vec
storage and access use Aeneas semantics. The slot representation and valid
scalar payloads must be established separately for the live Rust heap.
The result of the RefCell borrow and error payload conversion are parameters.
Only the direct VisitObject charge uses the ordinary Lean budget model.
Later diagnostic charges, diagnostic side effects, concrete borrow lifetimes,
drops, unwind and subsequent state effects are outside the result. No
production import certificate is earned.
