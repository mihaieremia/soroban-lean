// Independent runtime observations of the synthetic checked arithmetic exports.
// A fresh instance for each call isolates Rust's abort-time stack updates.
const fs = require("node:fs");
const assert = require("node:assert/strict");
const guest = new WebAssembly.Module(fs.readFileSync(process.argv[2]));
const encode = n => BigInt.asIntN(64, (n << 32n) | 4n);
const max = (1n << 32n) - 1n;
const inputs = [0n, 1n, 2n, 31n, 32n, 33n, 65535n, 65536n, 2147483647n, 2147483648n, max - 1n, max];
const results = {};
for (const [name, op] of Object.entries({
  credit: (a, b) => a + b,
  debit: (a, b) => a - b,
  scale: (a, b) => a * b,
  shift_left: (a, b) => b >= 32n ? null : BigInt.asUintN(32, a << b),
  shift_right: (a, b) => b >= 32n ? null : a >> b,
  quotient: (a, b) => b === 0n ? null : a / b,
  remainder: (a, b) => b === 0n ? null : a % b,
})) {
  const count = {returned: 0, trapped: 0};
  for (const a of inputs) for (const b of inputs) {
    const run = new WebAssembly.Instance(guest).exports[name];
    const expected = op(a, b);
    if (expected === null || expected < 0n || expected > max) {
      assert.throws(() => run(encode(a), encode(b)), WebAssembly.RuntimeError);
      count.trapped++;
    } else {
      assert.equal(run(encode(a), encode(b)), encode(expected));
      count.returned++;
    }
  }
  assert.ok(count.returned > 0 && count.trapped > 0);
  results[name] = count;
}
console.log(JSON.stringify(results));
