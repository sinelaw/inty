// inty: reject
// The second place holds numbers.
const o = { x: 1, y: 2 };
({ p: o.x, q: o.y } = { p: 1, q: "s" });
o.y.toFixed(1);
