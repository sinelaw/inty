// inty: accept
// A swap of places, and a number that starts with its point, divided.
const a = [1, 2];
[a[0], a[1]] = [a[1], a[0]];
const o = { x: 1, s: "a" };
({ p: o.x, q: o.s } = { p: .5 / a[0], q: "b" });
(o.x + o.s.length + a[0]).toFixed(1);
