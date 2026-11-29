// inty: reject
// A method read off its object and called detached has no `this`.
const o = { n: 1, get() { return this.n; } };
const g = o.get;
g().toFixed(0);
