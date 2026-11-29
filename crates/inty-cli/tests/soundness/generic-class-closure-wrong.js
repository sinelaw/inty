// inty: reject
// `q`'s closure passes a string to the callback, which has no `toFixed`.
class Pair {
  constructor(x) { this.x = x; this.on = (g) => g(this.x); }
}
const p = new Pair(2);
const q = new Pair("t");
q.on((n) => n.toFixed(0));
