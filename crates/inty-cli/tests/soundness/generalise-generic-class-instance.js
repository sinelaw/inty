// inty: reject
// One instance of a generic class is one type: a box of numbers holds
// numbers.
class Box {
  constructor(v) { this.v = v; }
  get() { return this.v; }
}
const b = new Box(1);
b.v.toUpperCase();
