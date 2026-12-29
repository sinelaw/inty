// inty: accept
// A class's static members, used by its own methods, by each other and
// from outside.
class Hull {
  constructor(w) { this.w = w; }
  static area(h) { return h.w * 2; }
  static twice(h) { return Hull.area(h) * 2; }
  static of(w) { return new Hull(w); }
  static get unit() { return 1; }
  static *widths() { yield 1; yield 2; }
  size() { return Hull.area(this); }
}
let n = Hull.twice(Hull.of(3)) + Hull.unit + new Hull(1).size();
for (const w of Hull.widths()) n += w;
n.toFixed(1);
