// inty: accept
// Classes that refer to each other are checked as a group and generalised
// after it.
class Item {
  constructor(list, v) { this.list = list; this.v = v; }
  owner() { return this.list; }
}
class List2 {
  constructor() { this.items = []; }
  add(v) { const n = new Item(this, v); this.items.push(n); return n; }
}
const l = new List2();
l.add(1).v.toFixed(0);
l.add(2).owner().items.length.toFixed(0);
