// inty: reject
// The second `next()` returns the generator's `return` value, a string,
// which has no `toFixed`.
function* g() { yield 1; return "s"; }
const it = g();
it.next();
it.next().value.toFixed(1);
