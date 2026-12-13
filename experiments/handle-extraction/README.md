# Host object lookup arithmetic

Run from the repository root with the locked offline Cargo, Lean and Aeneas
dependencies and a fresh output directory.

```sh
python3 -B experiments/handle-extraction/check.py --out .srbl/lookup
```

The runner rebuilds admission and object conversion in fresh directories.
It extracts two functions in the private host_object module directly with
Charon's start-from option. Aeneas ordinarily omits unreachable nonlocal
roots. After checking package, module, source span and structured body, the
runner sets only the two item_meta.is_local flags. The original and transformed
documents have separate pins excluding only the destination options.
The generated Lean file is used unchanged.

For every word, HostLookup.location_correct establishes the object conversion,
parity and table index from the extracted functions. HostLookup.lookup relates
both such indices to successful admission of a specified value in any modeled
frame. This includes the extracted format check. No table well-formedness
assumption is needed. The arithmetic proof handles either Lean platform width.
Only the pinned Linux build of the production dependencies was extracted.

This composes individual functions in Lean. It does not extract the surrounding
Host::relative_to_absolute control flow, table access, errors or charges. The
assumptions of the admission and object conversion replays also apply.
