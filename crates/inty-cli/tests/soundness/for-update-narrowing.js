// inty: accept
// A `for` loop's test narrows the binding its update writes: in the body
// `o` is a number.
/** function next(p: Number) => Number | Null */
function next(p) { return p > 3 ? null : p + 1; }
for (let o = next(0); o !== null; o = next(o)) o.toFixed(1);
