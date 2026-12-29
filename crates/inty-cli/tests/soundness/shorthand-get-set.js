// inty: accept
// Shorthand properties named `get` and `set`, beside accessors and methods.
const get = () => 1, set = x => x + 1;
const o = { get, set }, p = { set, get size() { return 2; } }, q = { get: 1, set() { return 3; } };
console.log(o.get() + o.set(1) + p.set(1) + p.size + q.get + q.set());
