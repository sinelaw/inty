// inty: accept
// What typed arrays share with arrays, and their own `copyWithin`.
const a = new Float32Array([3, 1, 2]);
a.fill(1, 0, 2).copyWithin(0, 1);
const b = a.map((x, i) => x * i), c = b.filter(x => x > 0);
let sum = 0;
c.forEach(x => { sum += x; });
const first = c.find(x => x > 1), at = c.findIndex(x => x > 1);
const n = c.reduce((s, x) => s + x, 0) + a.indexOf(1) + at + (first === undefined ? 0 : first);
const seen = c.some(x => x > 1) && c.every(x => x > 0) && !c.includes(7);
a.set([1, 2], 1);
a.set(new Float32Array([1]));
const d = Float32Array.from([1, 2], x => x * 2), e = Float64Array.from(["a", "bb"], s => s.length);
console.log((n + d[0] + e[1]).toFixed(1), seen);
