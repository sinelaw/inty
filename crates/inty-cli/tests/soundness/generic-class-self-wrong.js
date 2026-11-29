// inty: reject
// Through `self()`, `b` still holds a string.
class Cell {
  constructor(v) { this.v = v; }
  get() { return this.v; }
  self() { return this; }
}
const a = new Cell(1);
const b = new Cell("s");
a.self().get().toFixed(0);
b.self().get().toFixed(0);
