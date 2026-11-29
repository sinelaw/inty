// inty: accept
// A field holding a closure over `this`: each instance's closure reads
// its own `x`.
class Pair {
  constructor(x) { this.x = x; this.on = (g) => g(this.x); }
}
const p = new Pair(2);
const q = new Pair("t");
p.on((n) => n * 2).toFixed(0);
q.on((s) => s + "!").toUpperCase();
