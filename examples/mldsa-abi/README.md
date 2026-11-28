# ML-DSA verification fixture

`acvp-pure-valid.json` contains the public key, message, signature, and context for the shortest passing pure external verification test in each parameter set. The test IDs are 11 (ML-DSA-44), 43 (ML-DSA-65), and 70 (ML-DSA-87). Only public verification inputs are included.

The pinned Soroban host vendors these NIST ACVP test vectors from commit `a7f283cdc87d2d6dd93c1bac59e5622c5f9f8324`. The fixture changes the hex casing and omits unrelated fields. [NIST ACVP source projection](https://github.com/usnistgov/ACVP-Server/blob/a7f283cdc87d2d6dd93c1bac59e5622c5f9f8324/gen-val/json-files/ML-DSA-sigVer-FIPS204/internalProjection.json)
