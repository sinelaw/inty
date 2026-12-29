// inty: reject
// The `this` of a class made in a constructor isn't the constructor's.
class Outer {
  constructor() {
    this.n = 1;
    class In { get() { return this.n; } }
    this.v = new In().get();
  }
}
new Outer().v.toFixed(1);
