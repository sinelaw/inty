// inty: reject
// A class declared in a function captures the function's parameter: its
// instances' `x` is that parameter, a string here, whatever the class's
// own parameters are copied to.
function outer(x) {
  class Inner {
    constructor(v) { this.v = v; this.x = x; }
    m() { return this; }
  }
  return new Inner(1);
}
outer("s").x.toFixed(0);
