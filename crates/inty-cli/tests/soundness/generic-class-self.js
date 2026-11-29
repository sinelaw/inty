// inty: accept
// A method returning its own instance (`this`, the receiver, bound to
// the instance): each instance of the generic class is its own, through
// the receiver too.
class Cell {
  constructor(v) { this.v = v; }
  get() { return this.v; }
  self() { return this; }
}
const a = new Cell(1);
const b = new Cell("s");
a.self().get().toFixed(0);
b.self().get().toUpperCase();
