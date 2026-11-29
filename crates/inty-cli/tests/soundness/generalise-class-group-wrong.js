// inty: reject
// Classes checked as a group stay one type each: an item's owner is a
// list, which has no `v`.
class Item {
  constructor(list, v) { this.list = list; this.v = v; }
  owner() { return this.list; }
}
class List2 {
  constructor() { this.items = []; }
  add(v) { const n = new Item(this, v); this.items.push(n); return n; }
}
const l = new List2();
l.add(1).owner().v.toFixed(0);
