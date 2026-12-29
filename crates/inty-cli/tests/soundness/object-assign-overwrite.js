// inty: reject
// The source's `a` is stored over the target's, whose readers want a number.
const t = { a: 1 };
Object.assign(t, { a: "x" });
t.a.toFixed(1);
