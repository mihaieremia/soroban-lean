# Linked Wasmi call for the U32 ledger imports

One theorem covers the protocol-30 ledger version (`x/2`), ledger sequence (`x/3`), and maximum live-until ledger (`x/8`) imports. All three use a nullary Wasmi call with one I64 result carrying the complete U32Val payload. Each call uses its own checked ledger field or calculation.

The theorem starts at a reached Wasmi `Call` and takes the function and trampoline selected by the linker. It derives the raw reply from the shared Host dispatcher receipts. A successful call appends the I64 to the caller stack and resumes the saved successor. On a host trap, the same updated Store reaches the trap exit. In both cases the modeled Lean VM agrees with the shared Host meter and caller fuel in the Wasmi Store.

Run `scripts/test_native_ledger_u32_call.py` with the audited shared getter, linked x/2 dispatcher, and x/2 Wasmi call evidence directories. The checker verifies the pinned ABI bindings and evidence digests and replays the Wasmi call model, compiles the family theorem and audits its dependency axioms. The proof assumes the reached call's address, matched linker lookup, stack capacity, and a live shared Host under the existing receipts' borrow and metering premises.
