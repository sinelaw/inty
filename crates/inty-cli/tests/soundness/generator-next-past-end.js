// inty: reject
// The second `next()` finishes the generator: its `value` is `undefined`
// (the function's return value), so `.toFixed` throws a TypeError.
function* g() { yield 1; }
const it = g();
it.next();
it.next().value.toFixed(1);
