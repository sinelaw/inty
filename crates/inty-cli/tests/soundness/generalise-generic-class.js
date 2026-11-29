// inty: accept
// A generic class: each instance has its own type argument.
class Box {
  constructor(v) { this.v = v; }
  get() { return this.v; }
}
new Box(1).v.toFixed(0);
new Box("a").v.toUpperCase();
