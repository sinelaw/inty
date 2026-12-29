// inty: accept
// `set` takes a typed array of the same kind or numbers.
const a = new Uint8Array(4); a.set([1,2], 1); a.set(new Uint8Array(2)); const xs = [1].map(x => x); a.set(xs); console.log(a[0]);
