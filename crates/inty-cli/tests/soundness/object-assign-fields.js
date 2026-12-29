// inty: accept
// `Object.assign` gives its target, with the source's fields too.
const both = Object.assign({ a: 1, b: "x" }, { b: "y", c: true });
console.log(both.a.toFixed(1), both.b.toUpperCase(), both.c ? 1 : 2);
/** type Opt = { size: Number, name?: String } */
const o /*: Opt */ = { size: 1 };
Object.assign(o, { size: 2 });
class P { constructor() { this.n = 1; } }
console.log(Object.assign(new P(), { n: 2 }).n, o.size);
