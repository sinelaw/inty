// inty: accept
// A generic class's instances each have their own type, also where a
// parameter is reached only through a binding (the stored callback's
// type): `a` holds a function of numbers, `b` one of strings.
class Box {
  constructor(f) { this.f = f; }
  run(x) { return this.f(x); }
}
const a = new Box((n) => n + 1);
const b = new Box((s) => s.length);
a.run(1).toFixed(0);
b.run("abc").toFixed(0);
