// inty: accept
// A class expression is the class, wherever it is made.
const api = {};
const lib = {
  Rain: class { constructor(n) { this.n = n; } twice() { return this.n * 2; } },
  Snow: class extends Error { constructor(m) { super(m); this.deep = 3; } depth() { return this.deep; } },
};
const Point = class { constructor(x) { this.x = x; } add(o) { return new Point(this.x + o.x); } };
const Node2 = class Node2 { constructor() { this.k = 1; } same() { return new Node2(); } }, five = 5;
const made = k => class { constructor() { this.k = k; } };
function pick() { return class { name() { return "a"; } }; }
function make(name, C) { return new C(name); }
let Last = class { m() { return 1; } };
class Outer {
  Inner = class { constructor() { this.v = 1; } };
  make() { return new this.Inner().v; }
}
if (five > 4) lib.Rain = lib.Rain;
const text = new (pick())().name() + make("b", class { constructor(s) { this.s = s; } get() { return this.s; } }).get();
const sum = new lib.Rain(3).twice() + new lib.Snow("m").depth() + new Point(1).add(new Point(2)).x + new Node2().same().k +
  new (made(4))().k + new Last().m() + new Outer().make() + five;
text.length + sum.toFixed(1).length;
