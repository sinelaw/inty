// inty: reject
// The target itself, seen by its own name, does not get the new field in its type.
const t = { a: 1 };
Object.assign(t, { b: "x" });
t.b.toUpperCase();
