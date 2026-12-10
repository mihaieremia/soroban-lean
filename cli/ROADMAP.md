# Where srbl is going

- **Try it today.** Run the fee and storage examples, or try the lending pilot. The local CLI covers source extraction, proofs, Wasm tests, and reports. The CI workflow tests an installed wheel.
- **Make reviews easier.** Check live Antigravity and Grok sessions. Claude and Codex have passed live tests. Keep proposed proof changes easy to inspect and tie every result to the statement it checks.
- **Follow more calls.** The lending pilot follows two settlements. Extend that workflow to token transfers and other calls that cross contract boundaries.
- **Make it easier to install.** Publish versioned packages and keep the supported toolchain versions visible.
- **Revisit CodeQL if needed.** Charon already finds the Rust path to both storage calls in the example. Try CodeQL as an optional way to fill gaps in the static graph.
