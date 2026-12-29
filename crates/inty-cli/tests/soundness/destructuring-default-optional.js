// inty: accept
// A default takes the place of an optional field, or an element, that is
// missing.
const f = (o /*: { a?: Number, s?: String } */) => { const { a = 1, s = "x" } = o; return a.toFixed(1) + s.toUpperCase(); };
let b = 0;
const g = xs => { [b = 2] = xs; return b + 1; };
console.log(f({ a: 2 }), f({}), g([]));
