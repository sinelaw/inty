// inty: reject
// `b`'s callback takes a string: a number has no `length`, and
// `undefined.toFixed` throws.
class Box {
  constructor(f) { this.f = f; }
  run(x) { return this.f(x); }
}
const a = new Box((n) => n + 1);
const b = new Box((s) => s.length);
b.run(5).toFixed(0);
