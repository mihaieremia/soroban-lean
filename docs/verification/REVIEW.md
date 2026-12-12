# Independent source review

A successful source proof establishes a Lean proposition under the recorded assumptions. The reviewer determines whether that proposition, the chosen implementation and the requested observations represent the intended requirement. The [evidence policy](CONTRACT.md) checks each requested scope separately. Signing off on the model cannot establish equivalence to a compiled Wasm export.

## Reviewing a draft

1. Start from a fresh check and retain its reports, logs, implementation files and unsigned `srbl-review-v2` draft. Preserve earlier decisions and statement locks in separate files.
2. Compare `subject.goals` against the cited product requirements. Check the package, ABI order, endpoints, assumptions, domains, success and failure branches, observations and witnesses. Review initialization and every preservation case for an invariant.
3. Read the independently authored Lean signature, checked theorem types and model bodies. Follow the generated root and dispatcher in `provenance.json`. Inspect the external bindings and adapter differences. Treat any opaque call or missing correspondence as an open obligation until the checker has the required evidence.
4. An independent reviewer records the requirement author's identity in `author`, their own identity in `reviewer`, their assessment in `rationale`, and `approved` in `decision` only after review. Keep all other fields unchanged. Never have a proof worker or drafting agent approve its own work.
5. The repository owner enforces distinct authenticated participants through protected reviews. After approval, use `sha256sum reviewed.json` and configure the lowercase hash as `SRBL_REVIEW_SHA256` through protected CI settings. A proposed change must have no permission to set the pin, alter the trusted check job or bypass its result. Do not compute the expected pin from the file being checked during CI.

Names are declarations. The CLI rejects blank, placeholder or matching identities. The protected approval process authenticates them. A digest covers the exact reviewed bytes, so formatting changes also require updating the pin. A missing decision or pin keeps review open. A changed pin or dependency produces a diff with the old and new hashes. Compare the old and new drafts to inspect the text behind the hashes.

## What changes invalidate review

The draft binds the goal document, assumptions, scope, checked statement hashes, independent signature file, proof source, project Lean inputs, Lake imports, modeled dependencies, tools and implementation fingerprint. The checker reads the sources of Lake imports from the active checkout. It requires the standard Lake layout and available source files. Use a clean, trusted build environment with pinned toolchains and cached dependencies. This comparison assumes the workspace stays fixed during checking. It does not attest the compiler, the contents of the build cache or the operating system.

A helper or model can change behavior without changing a theorem type. The draft therefore covers entire source files, including definitions that a proof may depend on transitively. A tactic-only edit also causes a fresh check and a changed proof digest. This conservative policy may require reviewing unrelated edits in the same file. It never advances the statement lock automatically.

An accepted review records a decision about those inputs. The checker still requires fresh technical evidence. An explanation cannot waive a missing proof, signature check, witness or required scope. The v1 verification and review interfaces retain their existing semantics.
