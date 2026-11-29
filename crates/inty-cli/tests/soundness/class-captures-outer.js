// inty: accept
// A class declared in a function captures the function's parameter: its
// instances' `x` is that parameter, through `m()`'s `this` too, while the
// class's own parameter (`v`'s type) is the instance's.
function outer(x) {
  class Inner {
    constructor(v) { this.v = v; this.x = x; }
    m() { return this; }
  }
  return new Inner(1);
}
outer("s").m().x.toUpperCase();
outer("t").m().v.toFixed(0);
