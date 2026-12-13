#!/usr/bin/env bash
# Check the same collection API against the real Rust SDK and the audit shim.
set -euo pipefail
home=$(cd "$(dirname "$0")/../.." && pwd)
mkdir "${1:?pass a fresh output directory}"
cd "$1"
export CARGO_NET_OFFLINE=true GIT_ALLOW_PROTOCOL=file MATHLIB_NO_CACHE_ON_UPDATE=1
unset PYTHONPATH CARGO_TARGET_DIR
invoke_srbl() {
  if [[ -n ${SRBL_BIN:-} ]]; then "$SRBL_BIN" "$@"; else python3 "$home/cli/srbl.py" "$@"; fi
}
sed 's/quota-policy/collection-policy/g' "$home/tests/fixtures/quota/Cargo.toml" > Cargo.toml
sed 's/fee-split-contract/collection-policy/g' "$home/experiments/wasm/fee.lock" > Cargo.lock
mkdir src
cat >src/lib.rs <<'RUST'
#![no_std]
use soroban_sdk::{contract, contractimpl, Env, Vec, Map, Bytes, BytesN};

#[contract]
pub struct Collection;

#[contractimpl]
impl Collection {
    pub fn prepend(_env: Env, mut values: Vec<u32>, item: u32) -> Option<u32> {
        values.push_front(item);
        values.pop_front()
    }

    pub fn tail(_env: Env, mut bytes: Bytes) -> Option<u32> {
        match bytes.pop_back() {
            Some(x) => Some(x as u32),
            None => None,
        }
    }

    pub fn first(_env: Env, entries: Map<u32, u32>) -> Option<u32> {
        entries.values().first()
    }

    pub fn last(_env: Env, bytes: BytesN<32>) -> u32 {
        bytes.last_unchecked() as u32
    }
}

// Compile-only signature coverage, never invoked by an entrypoint.
impl Collection {
    pub fn all(env: Env, mut v: Vec<u32>, mut b: Bytes, n: BytesN<1>, m: Map<u32,u32>) {
      v.push_front(2); v.pop_front(); v.pop_front_unchecked(); v.pop_back(); v.pop_back_unchecked();
      v.first(); v.first_unchecked(); v.last(); v.last_unchecked(); v.get_unchecked(2);
      v.remove_unchecked(2); v.insert(2, 1); v.extend_from_slice(&[1,2]); v.extend_from_array([1]);
      Vec::from_slice(&env, &[2u32]); Vec::from_array(&env, [1u32]); Vec::<u32>::new(&env);
      b.remove(1); b.insert_from_bytes(1, Bytes::new(&env)); b.insert_from_slice(1,&[1]);
      b.insert_from_array(1,&[1]); b.extend_from_array(&[1]); b.extend_from_slice(&[1]); b.insert(0, 1);
      Bytes::from_array(&env, &[1]); Bytes::from_slice(&env, &[1]);
      b.remove_unchecked(0); b.pop_back(); b.pop_back_unchecked(); b.get_unchecked(1);
      b.first(); b.last(); b.first_unchecked(); b.last_unchecked();
      n.get(0); n.len(); n.is_empty(); n.get_unchecked(1); n.first(); n.last(); n.first_unchecked();
      n.last_unchecked(); n.to_bytes(); n.as_bytes(); n.into_bytes(); BytesN::from_array(&env,&[1]);
      m.values();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn production_sdk_samples() {
        let env = Env::default();
        let v = Vec::from_array(&env, [1, 2]);
        assert_eq!(Collection::prepend(env.clone(), v, 9), Some(9));
        assert_eq!(Collection::tail(env.clone(), Bytes::new(&env)), None);
        let b = Bytes::from_array(&env, &[5]);
        assert_eq!(Collection::tail(env.clone(), b), Some(5));
        let m = Map::from_array(&env, [(2, 9), (1, 7)]);
        assert_eq!(Collection::first(env.clone(), m), Some(7));
        let n = BytesN::from_array(&env, &[3; 32]);
        assert_eq!(Collection::last(env, n), 3);
    }
}
RUST
cargo test --locked --lib
stellar contract build
invoke_srbl init --soroban-lean "$home" --json >init.json
invoke_srbl extract --out extracted --json >extract.json
python3 "$home/aeneas-bridge/scripts/bind_collections.py" extracted/ContractAeneas lean
mkdir -p lean/.lake
ln -s "$home/examples/fee-split/lean/.lake/packages" lean/.lake/packages
python3 - "$home/examples/fee-split/lean/lake-manifest.json" <<'PY'
import json, os, sys
from pathlib import Path
src = Path(sys.argv[1])
lake = json.loads(src.read_text())
lake["name"] = "ContractAeneasAudit"
for pkg in lake["packages"]:
    if pkg["type"] == "path":
        pkg["dir"] = os.path.relpath(src.parent / pkg["dir"], "lean")
Path("lean/lake-manifest.json").write_text(json.dumps(lake))
PY
# Keep every added header in the real-SDK compile and the Lean type check.
python3 - "$home/aeneas-bridge/rust/collection-headers.txt" <<'PYCODE'
import re, sys
from pathlib import Path
headers = Path(sys.argv[1]).read_text()
calls = Path("lean/ContractAeneas/FunsExternal.lean").read_text()
for owner, name in re.findall(r"struct\.(\w+)\.html pub fn (\w+)", headers):
    if f"@soroban_sdk_aeneas_shim.{owner}.{name}\n" not in calls:
        raise SystemExit(f"unexercised SDK extension {owner}.{name}")
PYCODE
cd lean
cat >CollectionProof.lean <<'LEAN'
import ContractAeneas

open Aeneas Aeneas.Std Result
open collection_policy_srbl_audit soroban_sdk_aeneas_shim

theorem prependReturnsItem (env : Env) (v : Vec Std.U32) (x : Std.U32) :
    Collection.prepend env v x = ok (some x) := by
  simp [Collection.prepend, Vec.push_front, Vec.pop_front]

theorem firstEmpty (env : Env) :
    Collection.first env [] = ok none := by
  simp [Collection.first, Map.values, Vec.first]

theorem firstValue (env : Env) (k x : Std.U32) (entries : Map Std.U32 Std.U32) :
    Collection.first env ((k, x) :: entries) = ok (some x) := by
  simp [Collection.first, Map.values, Vec.first]

theorem lastByte (env : Env) (b : BytesN 32#usize) (rest : List Std.U8) (x : Std.U8)
    (h : b.val = rest ++ [x]) :
    Collection.last env b = ok (UScalar.cast .U32 x) := by
  simp [Collection.last, BytesN.last_unchecked, Bytes.last_unchecked, h, Vec.last_unchecked_append]

theorem tailEmpty (env : Env) :
    Collection.tail env [] = ok none := by
  simp [Collection.tail, Bytes.pop_back, Vec.pop_back]

theorem tailSuffix (env : Env) (xs : Bytes) (x : Std.U8) :
    Collection.tail env (xs ++ [x]) = ok (some (UScalar.cast .U32 x)) := by
  simp [Collection.tail, Bytes.pop_back, Vec.pop_back, lift]

#assert_module_standard_axioms
#assert_standard_axioms ContractAeneas
#assert_standard_axioms SorobanCollectionExternals
LEAN
lake build ContractAeneas
lake env lean CollectionProof.lean

# A stale return type must fail the generated external signature check.
sed '/@soroban_sdk_aeneas_shim.Vec.first$/s/Result (Option T)/Result Bool/' \
  ContractAeneas/FunsExternal.lean >WrongType.lean
if lake env lean WrongType.lean >wrong-type.log 2>&1; then
  echo "changed SDK return type was accepted" >&2
  exit 1
fi
grep -qi 'type mismatch' wrong-type.log

# Check the unmodified Cargo source through the public automatic workflow.
cd ..
invoke_srbl verify --auto --workspace . --soroban-lean "$home" --out automatic --jobs 2 --json > automatic.json
python3 - <<'PY'
import json
from pathlib import Path
report = json.loads(Path("automatic.json").read_text())
assert report["coverage"]["verdicts"] == {"checked_under_adapter": 4}
assert all(item["adapter"]["kind"] == "collection" and item["replay"] == "passed"
           for item in report["packages"]["collection-policy"]["endpoints"].values())
PY
