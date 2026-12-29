// inty: accept
// An array's `entries()` and `keys()`.
const xs = ["a", "bb"];
let n = 0;
for (const [i, x] of xs.entries()) n += i * x.length;
for (const i of xs.keys()) n += i;
console.log([...xs.keys()].length + n);
